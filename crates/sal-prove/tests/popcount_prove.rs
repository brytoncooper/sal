//! `popCount` in the prover: Tier 0 knows its range is `[0, width]` (bounding sums and array
//! indices without a solver, never more), the `QF_ABV` encoding agrees with the reference FIR
//! interpreter on every width's edge values, and a live solver proves the true bound while
//! refuting an off-by-one law with a replayed counterexample.

use sal_core::IntWidth;
use sal_mir::fir::{FirModule, SiteKind, lower_module_to_fir};
use sal_prove::interp::FirVal;
use sal_prove::smt::EncoderBugs;
use sal_prove::smt::diffcheck::differential_check;
use sal_prove::smt::encode_bv::BvDialect;
use sal_prove::smt::pool::{SolverKind, detect_solver, process_spawner};
use sal_prove::{ObligationVerdict, ProveInput, ProveOptions, SmtConfig, SmtEngine, TrustLevel, prove_module, tier0_module};
use std::time::Duration;

const SRC: &str = "function sumTwo(a: Int, b: Int) returns Int\n  return popCount(a) + popCount(b)\nend\n\
function pick9(xs: Array<Int, 9>, x: UInt8) returns Int\n  return arrayGet(xs, popCount(x))\nend\n\
function pick8(xs: Array<Int, 8>, x: UInt8) returns Int\n  return arrayGet(xs, popCount(x))\nend\n\
law popBound8(x: Int8)\n  ensures popCount(x) <= 8\nend\n\
law popBound16(x: UInt16)\n  ensures popCount(x) <= 16 and popCount(x) >= 0\nend\n\
law popNeg32(x: Int32)\n  ensures x >= 0 or popCount(x) >= 1\nend\n\
law popWrong64(x: Int64)\n  ensures popCount(x) < 64\nend\n";

fn fir() -> FirModule {
    let module = sal_core::parse_module(SRC).unwrap_or_else(|e| panic!("parse: {e}"));
    if let Err(e) = sal_core::check_module(&module) {
        panic!("check: {:?}", e.diagnostics);
    }
    lower_module_to_fir(&module, None).expect("fir")
}

fn tier0(fir: &FirModule, owner: &str, kind: SiteKind) -> Vec<bool> {
    let t = tier0_module(fir);
    let sites = fir.function(owner).map(|f| &f.sites).or_else(|| fir.law(owner).map(|l| &l.sites)).expect("owner");
    let set = t.get(owner).expect("tier0 owner");
    sites.iter().filter(|s| s.kind == kind).map(|s| set.contains(&s.id)).collect()
}

fn site(fir: &FirModule, owner: &str, kind: SiteKind) -> String {
    let sites = fir.function(owner).map(|f| &f.sites).or_else(|| fir.law(owner).map(|l| &l.sites)).expect("owner");
    format!("{owner}#s{}", sites.iter().find(|s| s.kind == kind).expect("site").id.0)
}

#[test]
fn tier0_knows_the_popcount_range_and_nothing_more() {
    let fir = fir();
    assert_eq!(tier0(&fir, "sumTwo", SiteKind::AddOverflow), vec![true], "two counts of at most 64 cannot overflow");
    assert_eq!(tier0(&fir, "pick9", SiteKind::ArrayBounds), vec![true], "0..=8 indexes a 9-element array");
    assert_eq!(tier0(&fir, "pick8", SiteKind::ArrayBounds), vec![false], "popCount(255) == 8 is out of bounds of 8");
    assert_eq!(tier0(&fir, "popBound8", SiteKind::Ensures), vec![true], "a law inlines `popCount(Int8) <= 8`");
    assert_eq!(tier0(&fir, "popWrong64", SiteKind::Ensures), vec![false], "`popCount(-1) == 64` refutes `< 64`");
}

fn edges(w: IntWidth) -> Vec<Vec<FirVal>> {
    let (min, max) = (w.min_val(), w.max_val());
    let alt = 0x5555_5555_5555_5555_i128 & max;
    [0, 1, -1, 2, min, max, alt, max - alt, min + 1, max - 1]
        .into_iter()
        .filter(|v| w.in_range(*v))
        .map(|v| vec![FirVal::Int(v, w)])
        .collect()
}

#[test]
fn bitvector_encoding_agrees_with_the_interpreter() {
    let fir = fir();
    for (owner, w) in [("popBound8", IntWidth::Int8), ("popBound16", IntWidth::UInt16), ("popNeg32", IntWidth::Int32), ("popWrong64", IntWidth::Int64)] {
        let (bad, compared) = differential_check(&fir, owner, &BvDialect, EncoderBugs::default(), &edges(w)).expect("encode");
        assert!(bad.is_empty() && compared > 0, "{owner}: {bad:?} ({compared} compared)");
    }
}

#[test]
fn live_solvers_prove_bounds_and_refute_off_by_one() {
    let found: Vec<_> = [SolverKind::Bitwuzla, SolverKind::Z3].into_iter().filter_map(detect_solver).collect();
    if found.is_empty() {
        eprintln!("skipping: neither bitwuzla nor z3 is installed");
        return;
    }
    let fir = fir();
    for info in found {
        let engine = SmtEngine { kind: info.kind, spawner: process_spawner(&info), preamble: info.kind.preamble() };
        let opts = ProveOptions { smt: Some(SmtConfig { engines: vec![engine], jobs: 2, timeout: Duration::from_secs(20), bugs: EncoderBugs::default() }), ..ProveOptions::default() };
        let report = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &[] }, None, &opts);
        let verdict = |owner: &str| report.verdict(&site(&fir, owner, SiteKind::Ensures)).cloned();
        assert!(matches!(verdict("popBound16"), Some(ObligationVerdict::Proved(_))), "{}", report.render_human());
        assert_eq!(verdict("popNeg32"), Some(ObligationVerdict::Proved(TrustLevel::Smt1)), "{}", report.render_human());
        match verdict("popWrong64") {
            Some(ObligationVerdict::Refuted { counterexample, replay_verified: true }) => assert_eq!(counterexample, "x = -1"),
            other => panic!("popWrong64 must be refuted at x = -1, got {other:?}\n{}", report.render_human()),
        }
        assert!(report.soundness_errors.is_empty(), "{:?}", report.soundness_errors);
    }
}
