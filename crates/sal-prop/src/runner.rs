//! Running laws: regression replay, exhaustive or boundary-biased random cases, shrinking,
//! discard accounting, and the time-boxed pre-filter for `sal prove`.

use crate::generate::{
    GenMode, decode_tape, default_seed, domain_size, key_boundary_case, key_boundary_count, nth_values, random_tape, values_to_tape,
};
use crate::regressions::RegressionStore;
use crate::rng::{ChoiceTape, SplitMix64};
use crate::shrink::{DEFAULT_MAX_SHRINK_PROBES, shrink_failure};
use crate::value::{PropValue, encode_words};
use crate::{CaseExecutor, ExecOutcome, PropLaw};
use std::time::{Duration, Instant};

/// Property-test settings.
#[derive(Debug, Clone)]
pub struct PropConfig {
    /// Random cases per law (when the domain is not enumerated).
    pub cases: u32,
    /// Seed for every law; `None` derives one per law ([`default_seed`]).
    pub seed: Option<u64>,
    /// Domains with at most this many values are enumerated exhaustively.
    pub exhaustive_limit: u64,
    /// A law that passed no case and discarded more than this percentage gives up.
    pub max_discard_percent: u32,
    pub max_shrink_probes: u32,
    /// Where failing tapes are persisted and replayed first.
    pub regressions: Option<RegressionStore>,
}

impl Default for PropConfig {
    fn default() -> Self {
        Self {
            cases: 1000,
            seed: None,
            exhaustive_limit: 4096,
            max_discard_percent: 90,
            max_shrink_probes: DEFAULT_MAX_SHRINK_PROBES,
            regressions: None,
        }
    }
}

/// A shrunk failing input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Counterexample {
    /// `(parameter name, shrunk value)` in parameter order.
    pub values: Vec<(String, PropValue)>,
    /// The failure every shrink step preserved.
    pub outcome: ExecOutcome,
    pub shrink_steps: u32,
    pub shrink_probes: u32,
    /// Canonical tape of the shrunk values (what the regression store keeps).
    pub tape: ChoiceTape,
    /// Index of the failing case before shrinking (`0` for a regression replay).
    pub case_index: u64,
    /// The failure came from a stored regression tape.
    pub from_regression: bool,
}

/// Verdict for one law.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LawStatus {
    /// Every value of the (small) domain was checked.
    Exhausted { cases: u64, discarded: u64 },
    /// `cases` random / boundary inputs were checked.
    Passed { cases: u64, discarded: u64 },
    Failed(Box<Counterexample>),
    /// Too many inputs were discarded by `requires` to say anything.
    GaveUp { cases: u64, discarded: u64 },
}

/// Result of running one law.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LawReport {
    pub name: String,
    /// The seed the random stream used (replay with the same seed).
    pub seed: u64,
    pub status: LawStatus,
    pub elapsed: Duration,
}

/// Counts of one batch of cases, and its first failure.
struct CaseRun {
    passed: u64,
    discarded: u64,
    failure: Option<(Vec<PropValue>, ExecOutcome, u64)>,
}

// @sace-calls encode_words
// @sace-calls run_law
/// Runs cases until the first failure, the end of `cases`, or `deadline`.
fn prop_run_cases(
    exec: &mut dyn CaseExecutor,
    law: &PropLaw<'_>,
    cases: impl Iterator<Item = Vec<PropValue>>,
    deadline: Option<Instant>,
) -> CaseRun {
    let shapes = law.shapes();
    let mut run = CaseRun { passed: 0, discarded: 0, failure: None };
    for (index, values) in (0u64..).zip(cases) {
        if deadline.is_some_and(|d| Instant::now() >= d) {
            break;
        }
        match exec.run_law(law.name, &encode_words(&shapes, &values)) {
            ExecOutcome::Pass => run.passed += 1,
            ExecOutcome::Discard => run.discarded += 1,
            fail @ ExecOutcome::Fail { .. } => {
                run.failure = Some((values, fail, index));
                break;
            }
        }
    }
    run
}

// @sace-calls random_tape
// @sace-calls key_boundary_count
// @sace-calls key_boundary_case
/// The case stream of `seed` (exactly `cases` inputs): one all-zero case, the deterministic
/// key-boundary cases (`MIN`, `MAX`, `1`, `-1` per leaf; at most half the budget), ~10%
/// random boundary combinations, then mixed boundary / small / uniform draws.
fn prop_random_cases(shapes: &[crate::PropShape], seed: u64, cases: u32) -> impl Iterator<Item = Vec<PropValue>> + '_ {
    let mut rng = SplitMix64::new(seed);
    let keys = u32::try_from(key_boundary_count(shapes)).unwrap_or(u32::MAX).min(cases / 2);
    let boundary = keys.saturating_add((cases / 10).max(1));
    (0..cases).map(move |i| match i {
        0 => decode_tape(shapes, &ChoiceTape::new()),
        i if i <= keys => key_boundary_case(shapes, usize::try_from(i - 1).unwrap_or(0)),
        i if i <= boundary => random_tape(shapes, &mut rng, GenMode::Boundary).1,
        _ => random_tape(shapes, &mut rng, GenMode::Mixed).1,
    })
}

// @sace-calls shrink_failure
// @sace-calls values_to_tape
/// Shrinks a failure into a [`Counterexample`].
fn prop_counterexample(
    exec: &mut dyn CaseExecutor,
    law: &PropLaw<'_>,
    (values, outcome, case_index): (Vec<PropValue>, ExecOutcome, u64),
    max_probes: u32,
    from_regression: bool,
) -> Counterexample {
    let shrunk = shrink_failure(exec, law, values, outcome, max_probes);
    let tape = values_to_tape(&law.shapes(), &shrunk.values);
    let values = law.params.iter().map(|(n, _)| n.clone()).zip(shrunk.values).collect();
    Counterexample {
        values,
        outcome,
        shrink_steps: shrunk.steps,
        shrink_probes: shrunk.probes,
        tape,
        case_index,
        from_regression,
    }
}

/// `true` when nothing passed and more than `max_percent` of the cases were discarded.
fn prop_gave_up(passed: u64, discarded: u64, max_percent: u32) -> bool {
    let total = passed.saturating_add(discarded);
    passed == 0 && total > 0 && discarded.saturating_mul(100) > total.saturating_mul(u64::from(max_percent))
}

// @sace-calls default_seed
// @sace-calls prop_run_cases
// @sace-calls prop_random_cases
// @sace-calls prop_counterexample
// @sace-calls prop_gave_up
// @sace-calls load
// @sace-calls save
// @sace-calls domain_size
// @sace-calls nth_values
/// Property-tests one law: stored regressions first, then the whole domain when it has at most
/// `exhaustive_limit` values, else `cases` boundary-biased random inputs. A failure is shrunk
/// and (with a regression store) persisted.
pub fn run_law(exec: &mut dyn CaseExecutor, law: &PropLaw<'_>, config: &PropConfig) -> LawReport {
    let start = Instant::now();
    let seed = config.seed.unwrap_or_else(|| default_seed(law));
    let shapes = law.shapes();
    let finish = |status: LawStatus| LawReport { name: law.name.to_string(), seed, status, elapsed: start.elapsed() };
    let stored = config.regressions.as_ref().map(|s| s.load(law)).unwrap_or_default();
    let replay = prop_run_cases(exec, law, stored.iter().map(|t| decode_tape(&shapes, t)), None);
    if let Some(failure) = replay.failure {
        let cx = prop_counterexample(exec, law, (failure.0, failure.1, 0), config.max_shrink_probes, true);
        return finish(LawStatus::Failed(Box::new(cx)));
    }
    let size = domain_size(&shapes).filter(|n| *n <= config.exhaustive_limit);
    let exhaustive = size.is_some();
    let run = match size {
        Some(size) => prop_run_cases(exec, law, (0..size).map(|i| nth_values(&shapes, i)), None),
        None => prop_run_cases(exec, law, prop_random_cases(&shapes, seed, config.cases), None),
    };
    if let Some(failure) = run.failure {
        let cx = prop_counterexample(exec, law, failure, config.max_shrink_probes, false);
        if let Some(store) = &config.regressions {
            let _ = store.save(law, &cx.tape);
        }
        return finish(LawStatus::Failed(Box::new(cx)));
    }
    let (cases, discarded) = (run.passed + run.discarded, run.discarded);
    finish(if prop_gave_up(run.passed, run.discarded, config.max_discard_percent) {
        LawStatus::GaveUp { cases, discarded }
    } else if exhaustive {
        LawStatus::Exhausted { cases, discarded }
    } else {
        LawStatus::Passed { cases, discarded }
    })
}

// @sace-calls run_law
/// Property-tests every law in order.
pub fn run_laws(exec: &mut dyn CaseExecutor, laws: &[PropLaw<'_>], config: &PropConfig) -> Vec<LawReport> {
    laws.iter().map(|law| run_law(exec, law, config)).collect()
}

/// Result of [`run_prefilter`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrefilterOutcome {
    /// A shrunk counterexample: the law is false, no proof attempt is needed.
    Counterexample(Box<Counterexample>),
    /// No counterexample within the budget; `exhausted` when the whole domain was checked.
    NoCounterexample { cases: u64, discarded: u64, exhausted: bool },
}

// @sace-calls default_seed
// @sace-calls prop_run_cases
// @sace-calls prop_random_cases
// @sace-calls prop_counterexample
// @sace-calls domain_size
// @sace-calls nth_values
/// Fast fail-first pre-check before a proof attempt: at most `max_cases` inputs (exhaustive
/// when the domain fits) within the `budget` wall-clock time (e.g. 256 cases / 5 ms), with the
/// law's default seed. Shrinking a found failure is not time-boxed (it is bounded by probes).
pub fn run_prefilter(exec: &mut dyn CaseExecutor, law: &PropLaw<'_>, max_cases: u32, budget: Duration) -> PrefilterOutcome {
    let deadline = Instant::now().checked_add(budget);
    let shapes = law.shapes();
    let size = domain_size(&shapes).filter(|n| *n <= u64::from(max_cases));
    let run = match size {
        Some(size) => prop_run_cases(exec, law, (0..size).map(|i| nth_values(&shapes, i)), deadline),
        None => prop_run_cases(exec, law, prop_random_cases(&shapes, default_seed(law), max_cases), deadline),
    };
    if let Some(failure) = run.failure {
        let cx = prop_counterexample(exec, law, failure, DEFAULT_MAX_SHRINK_PROBES, false);
        return PrefilterOutcome::Counterexample(Box::new(cx));
    }
    let cases = run.passed + run.discarded;
    PrefilterOutcome::NoCounterexample { cases, discarded: run.discarded, exhausted: size == Some(cases) }
}
