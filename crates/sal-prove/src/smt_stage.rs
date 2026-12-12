//! The SMT stage of `sal prove`: encode every open obligation, ask every engine, and turn
//! answers into verdicts. `unsat` from every engine proves (`smt2` with two engines, `smt1`
//! with one); a `sat` model is a refutation only if it replays (on the `FIR` reference
//! interpreter, and on the JIT law harness for laws); a model that does not replay is unknown
//! (spurious under loop / callee abstraction); a model that replays while another engine said
//! `unsat` is a soundness error.

use crate::engine::Verdicts;
use crate::obligation::{Obligation, ObligationVerdict, TrustLevel};
use crate::prefilter::PrefilterLaw;
use crate::replay::{replay_fir, replay_jit};
use crate::report::ProveReport;
use crate::smt::encode_bv::BvDialect;
use crate::smt::encode_lia::LiaDialect;
use crate::smt::model::{decode_params, model_text, parse_model};
use crate::smt::pool::{SolverKind, run_pool};
use crate::smt::vc::{SmtQuery, encode_owner};
use crate::smt::worker::{SolverAnswer, Spawner};
use crate::smt::{Dialect, EncoderBugs};
use sal_mir::fir::{FirModule, SiteId};
use sal_prop::CaseExecutor;
use std::collections::{BTreeMap, BTreeSet};
use std::time::Duration;

/// One SMT engine: its kind, how to start a worker, and the worker preamble.
#[derive(Clone)]
pub struct SmtEngine {
    pub kind: SolverKind,
    pub spawner: Spawner,
    pub preamble: String,
}

impl std::fmt::Debug for SmtEngine {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "SmtEngine({:?})", self.kind)
    }
}

/// SMT stage settings.
#[derive(Debug, Clone)]
pub struct SmtConfig {
    pub engines: Vec<SmtEngine>,
    pub jobs: usize,
    pub timeout: Duration,
    pub bugs: EncoderBugs,
}

/// Queries of `owner` in dialect `d`, by site (`Err`: not encodable).
fn smt_owner_queries(fir: &FirModule, owner: &str, d: &dyn Dialect, bugs: EncoderBugs) -> Result<BTreeMap<SiteId, SmtQuery>, String> {
    Ok(encode_owner(fir, owner, d, bugs)?.into_iter().map(|q| (q.site, q)).collect())
}

/// The verdict a `sat` model implies (and a soundness error when another engine said `unsat`).
// @sace-calls parse_model
// @sace-calls decode_params
// @sace-calls replay_fir
// @sace-calls replay_jit
// @sace-calls model_text
fn smt_model_verdict(fir: &FirModule, o: &Obligation, q: &SmtQuery, model: &str, laws: &[PrefilterLaw], exec: Option<&mut dyn CaseExecutor>) -> ObligationVerdict {
    let vals = match parse_model(model).and_then(|m| decode_params(fir, &q.params, &m)) {
        Ok(v) => v,
        Err(e) => return ObligationVerdict::Unknown(format!("unreadable model: {e}")),
    };
    let on_fir = replay_fir(fir, &o.owner, &o.site, &vals);
    let law = laws.iter().find(|l| l.name == o.owner);
    let on_jit = match (law, exec) {
        (Some(l), Some(e)) => replay_jit(e, fir, l, &o.site, &vals),
        _ => None,
    };
    let text = model_text(fir, &q.params, &vals);
    match (on_fir, on_jit) {
        (Some(true), None | Some(true)) | (None, Some(true)) => ObligationVerdict::Refuted { counterexample: text, replay_verified: true },
        (Some(true), Some(false)) => ObligationVerdict::Unknown(format!("model replays on FIR but not on the JIT: {text}")),
        _ if q.abstracted => ObligationVerdict::Unknown(format!("spurious model under loop/callee abstraction: {text}")),
        _ => ObligationVerdict::Unknown(format!("model does not replay (encoding mismatch): {text}")),
    }
}

/// Encodes every owner of `open` obligations: one row of queries (one per engine) per
/// obligation, or the reason it cannot be encoded.
fn smt_rows(fir: &FirModule, open: &[&Obligation], cfg: &SmtConfig) -> (Vec<(usize, Vec<SmtQuery>)>, Verdicts) {
    let lia_ok = cfg.engines.len() == 1 && cfg.engines[0].kind == SolverKind::Z3;
    let owners: BTreeSet<&str> = open.iter().map(|o| o.owner.as_str()).collect();
    let mut bv = BTreeMap::new();
    let mut lia = BTreeMap::new();
    for owner in owners {
        bv.insert(owner, smt_owner_queries(fir, owner, &BvDialect, cfg.bugs));
        if lia_ok {
            lia.insert(owner, smt_owner_queries(fir, owner, &LiaDialect, cfg.bugs).ok());
        }
    }
    let mut rows = Vec::new();
    let mut verdicts = Verdicts::new();
    for (i, o) in open.iter().enumerate() {
        let q = match bv.get(o.owner.as_str()) {
            Some(Ok(m)) => m.get(&o.site.id).cloned(),
            Some(Err(e)) => {
                verdicts.insert(o.id(), ObligationVerdict::Unknown(format!("not SMT-encodable: {e}")));
                continue;
            }
            None => None,
        };
        let Some(q) = q else {
            verdicts.insert(o.id(), ObligationVerdict::Unknown("no SMT goal for this site".into()));
            continue;
        };
        let lia_q = lia.get(o.owner.as_str()).and_then(|m| m.as_ref()).and_then(|m| m.get(&o.site.id)).cloned();
        rows.push((i, cfg.engines.iter().map(|_| lia_q.clone().unwrap_or_else(|| q.clone())).collect()));
    }
    (rows, verdicts)
}

// @sace-calls smt_owner_queries
// @sace-calls smt_rows
// @sace-calls run_pool
// @sace-calls smt_model_verdict
/// SMT verdicts for `open` obligations (soundness errors go to `report`).
pub(crate) fn smt_stage(fir: &FirModule, open: &[&Obligation], cfg: &SmtConfig, laws: &[PrefilterLaw], mut exec: Option<&mut dyn CaseExecutor>, report: &mut ProveReport) -> Verdicts {
    let (rows, mut verdicts) = smt_rows(fir, open, cfg);
    let spawners: Vec<(Spawner, String)> = cfg.engines.iter().map(|e| (std::sync::Arc::clone(&e.spawner), e.preamble.clone())).collect();
    let queries: Vec<Vec<SmtQuery>> = rows.iter().map(|(_, qs)| qs.clone()).collect();
    let answers = run_pool(&spawners, &queries, cfg.jobs, cfg.timeout);
    let trust = if cfg.engines.len() >= 2 { TrustLevel::Smt2 } else { TrustLevel::Smt1 };
    for ((i, qs), ans) in rows.iter().zip(answers) {
        let o = open[*i];
        let unsat = ans.iter().filter(|a| **a == SolverAnswer::Unsat).count();
        let model = ans.iter().zip(qs).find_map(|(a, q)| if let SolverAnswer::Sat(Some(m)) = a { Some((q, m.clone())) } else { None });
        let v = if !ans.is_empty() && unsat == ans.len() {
            ObligationVerdict::Proved(trust)
        } else if let Some((q, m)) = model {
            let v = smt_model_verdict(fir, o, q, &m, laws, exec.as_mut().map(|e| &mut **e as &mut dyn CaseExecutor));
            if v.is_refuted() && unsat > 0 {
                report.soundness_errors.push(format!("a solver answered unsat for `{}` but a replayed model fails it", o.id()));
            }
            v
        } else {
            let why: Vec<String> = ans.iter().filter_map(|a| if let SolverAnswer::Unknown(w) = a { Some(w.clone()) } else { None }).collect();
            ObligationVerdict::Unknown(if why.is_empty() { "solvers disagree".into() } else { why.join("; ") })
        };
        verdicts.insert(o.id(), v);
    }
    verdicts
}
