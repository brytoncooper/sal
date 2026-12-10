//! Core differential execution engine: Ref Interpreter <-> Cranelift JIT <-> WASM 1.0 <-> AOT + Numeric oracles.

use crate::bigdec::verify_decimal_oracle_batch;
use crate::diff_exec::{AotRtCache, node_available, run_wasm_f64_batch, run_wasm_i64_batch};
use crate::diff_modes::{run_emit_step, run_rich_and_negative_step};
use crate::diff_wave1::run_decimal_diff_case;
use crate::gen_ast::{AstProgram, generate_ast_program, render_ast_program};
use crate::gen_ast_eval::eval_ast_program;
use crate::gen_numeric::{generate_float_case, generate_width_case};
use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sal_codegen::runtime::{sal_rt_dec_mark, sal_rt_live_allocations};
use sal_codegen::{JitError, compile_module_native, compile_module_wasm};
use sal_core::{Module, check_module, parse_module};
use std::fmt::Display;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

#[derive(Debug, Clone, Copy)]
pub struct DiffConfig {
    pub run_aot: bool,
    pub run_emit: bool,
    pub check_global_leaks: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JitCallOutcome {
    Value(i64),
    RuntimeTrap,
    FunctionNotFound,
    OtherJitError,
}

impl JitCallOutcome {
    #[must_use]
    pub(crate) const fn value(self) -> Option<i64> {
        match self { Self::Value(v) => Some(v), _ => None }
    }

    #[must_use]
    pub(crate) const fn oracle_value(self) -> Option<Option<i64>> {
        match self {
            Self::Value(v) => Some(Some(v)),
            Self::RuntimeTrap => Some(None),
            Self::FunctionNotFound | Self::OtherJitError => None,
        }
    }
}

pub fn map_jit_result(res: Result<i64, JitError>) -> JitCallOutcome {
    match res {
        Ok(v) => JitCallOutcome::Value(v),
        Err(JitError::RuntimeTrap { .. }) => JitCallOutcome::RuntimeTrap,
        Err(JitError::FunctionNotFound(_)) => JitCallOutcome::FunctionNotFound,
        Err(_) => JitCallOutcome::OtherJitError,
    }
}

pub(crate) fn parse_checked_module(src: &str) -> Option<Module> {
    let module = parse_module(src).ok()?;
    check_module(&module).ok()?;
    Some(module)
}

pub(crate) fn parse_and_check_or_record(
    pillar: &str, sigs: (&str, &str), detail_prefix: &str, seed: u64, src: &str, bugs: &BugRegistry,
) -> Option<Module> {
    let fmt_err = |err: &dyn Display| if detail_prefix.is_empty() { format!("{err}") } else { format!("{detail_prefix}{err}") };
    let module = match parse_module(src) {
        Ok(m) => m,
        Err(e) => { let _ = bugs.record_non_source_bug(pillar, sigs.0, &fmt_err(&e), seed, src); return None; }
    };
    if let Err(e) = check_module(&module) {
        let _ = bugs.record_non_source_bug(pillar, sigs.1, &fmt_err(&e), seed, src);
        return None;
    }
    Some(module)
}

pub(crate) fn generate_non_decimal_ast(rng: &mut Rng, allow_traps: bool) -> AstProgram {
    loop {
        let seed = rng.next_u64();
        let cand = generate_ast_program(rng, seed, allow_traps);
        if !cand.use_decimal { return cand; }
    }
}

/// Parse, check, JIT-compile, and call `entry() -> i64`, preserving exact error categories.
pub fn eval_jit_i64_outcome(src: &str) -> Result<JitCallOutcome, &'static str> {
    let m = parse_module(src).map_err(|_| "parse_fail")?;
    check_module(&m).map_err(|_| "check_fail")?;
    let jit = compile_module_native(&m).map_err(|_| "jit_compile_fail")?;
    Ok(map_jit_result(jit.call_i64("entry", &[])))
}

#[must_use]
pub fn classify_jit_outcome(outcome: JitCallOutcome, expected: Option<i64>) -> Option<&'static str> {
    match (outcome, expected) {
        (JitCallOutcome::FunctionNotFound, _) => Some("jit_function_not_found"),
        (JitCallOutcome::OtherJitError, _) => Some("jit_call_error"),
        (JitCallOutcome::Value(got), Some(exp)) if got != exp => Some("jit_value_mismatch"),
        (JitCallOutcome::Value(_), None) => Some("jit_missed_trap"),
        (JitCallOutcome::RuntimeTrap, Some(_)) => Some("jit_unexpected_trap"),
        (JitCallOutcome::Value(_), Some(_)) | (JitCallOutcome::RuntimeTrap, None) => None,
    }
}

/// Exact-signature classifier for JIT `i64` shrinker predicates.
#[must_use]
pub fn classify_jit_i64_divergence(src: &str, expected: Option<i64>) -> Option<String> {
    match eval_jit_i64_outcome(src) {
        Err(stage) => Some(stage.to_string()),
        Ok(outcome) => classify_jit_outcome(outcome, expected).map(ToString::to_string),
    }
}

#[must_use]
pub fn classify_wasm_outcome(wasm_val: Option<i64>, expected: Option<i64>, jit_val: Option<i64>) -> Option<&'static str> {
    match (wasm_val, expected) {
        (Some(w), Some(exp)) if w != exp => Some("wasm_value_mismatch"),
        (None, Some(_)) => Some("wasm_unexpected_trap"),
        (Some(_), None) => Some("wasm_missed_trap"),
        _ if wasm_val != jit_val => Some("wasm_jit_mismatch"),
        _ => None,
    }
}

// @sace-calls parse_checked_module
// @sace-calls oracle_value
/// Exact-signature classifier for WASM `i64` shrinker predicates.
#[must_use]
pub fn classify_wasm_i64_divergence(src: &str, expected: Option<i64>) -> Option<String> {
    let m = parse_checked_module(src)?;
    let jit = compile_module_native(&m).ok()?;
    let jit_val = map_jit_result(jit.call_i64("entry", &[])).oracle_value()?;
    let Ok(wasm) = compile_module_wasm(&m) else { return Some("wasm_compile_fail".to_string()); };
    let Ok(map) = run_wasm_i64_batch(&[("c", "entry", wasm.bytes.as_slice())]) else { return Some("wasm_exec_error".to_string()); };
    let Some(&wasm_val) = map.get("c") else { return Some("wasm_missing_result".to_string()); };
    classify_wasm_outcome(wasm_val, expected, jit_val).map(ToString::to_string)
}

// @sace-calls parse_checked_module
pub fn classify_decimal_leak(cand: &str) -> Option<String> {
    let m = parse_checked_module(cand)?;
    let j = compile_module_native(&m).ok()?;
    let b = sal_rt_dec_mark();
    if matches!(j.call_i64("entry", &[]), Err(JitError::FunctionNotFound(_))) { return None; }
    (sal_rt_dec_mark() != b).then(|| "decimal_handle_leak".to_string())
}

pub(crate) fn check_live_allocations_zero(
    check_global: bool, target: (&str, &str), context: &str, seed: u64, src: &str, bugs: &BugRegistry,
) -> bool {
    if !check_global { return true; }
    let live = sal_rt_live_allocations();
    if live != 0 {
        let _ = bugs.record_non_source_bug(target.0, target.1, &format!("sal_rt_live_allocations() == {live} {context}"), seed, src);
        return false;
    }
    true
}

// @sace-calls check_live_allocations_zero
pub(crate) fn verify_leak_clean(
    mark_before: i64, check_global: bool, pillar: &str, seed: u64, src: &str, bugs: &BugRegistry,
) {
    let mark_after = sal_rt_dec_mark();
    if mark_after != mark_before {
        let _ = bugs.record_classified_bug(
            pillar, "decimal_handle_leak", &format!("sal_rt_dec_mark grew from {mark_before} to {mark_after}"),
            seed, src, classify_decimal_leak,
        );
    }
    let _ = check_live_allocations_zero(
        check_global, (pillar, "runtime_live_allocations_nonzero"), "after single-thread JIT call", seed, src, bugs,
    );
}

pub(crate) struct PendingWasm {
    pub name: String,
    pub seed: u64,
    pub expected: Option<i64>,
    pub jit_val: Option<i64>,
    pub src: String,
    pub bytes: Vec<u8>,
}

pub(crate) fn flush_wasm_i64_batch(
    pending: &[PendingWasm],
    on_value: impl Fn(&PendingWasm, Option<i64>),
    on_missing: impl Fn(&PendingWasm),
    on_batch_err: impl Fn(&str),
) {
    if pending.is_empty() { return; }
    let refs: Vec<(&str, &str, &[u8])> = pending.iter().map(|p| (p.name.as_str(), "entry", p.bytes.as_slice())).collect();
    match run_wasm_i64_batch(&refs) {
        Ok(map) => {
            for p in pending {
                match map.get(&p.name) {
                    Some(&wasm_val) => on_value(p, wasm_val),
                    None => on_missing(p),
                }
            }
        }
        Err(err) => on_batch_err(&err),
    }
}

// @sace-calls parse_and_check_or_record
// @sace-calls value
fn run_single_i64_case(
    name: &str, seed: u64, src: String, expected: Option<i64>, cfg: DiffConfig, bugs: &BugRegistry, pending_wasm: &mut Vec<PendingWasm>,
) {
    let Some(module) = parse_and_check_or_record(
        "diff", ("gen_parse_fail", "gen_check_fail"), &format!("{name}: "), seed, &src, bugs,
    ) else { return };
    let jit = match compile_module_native(&module) {
        Ok(j) => j,
        Err(e) => {
            let _ = bugs.record_classified_bug("diff", "jit_compile_fail", &format!("{name}: {e}"), seed, &src, |c| {
                classify_jit_i64_divergence(c, expected)
            });
            return;
        }
    };
    let mark = sal_rt_dec_mark();
    let outcome = map_jit_result(jit.call_i64("entry", &[]));
    verify_leak_clean(mark, cfg.check_global_leaks, "diff", seed, &src, bugs);
    if let Some(sig) = classify_jit_outcome(outcome, expected) {
        let detail = format!("{name}: ref={expected:?} jit={outcome:?}");
        let _ = bugs.record_classified_bug("diff", sig, &detail, seed, &src, |c| classify_jit_i64_divergence(c, expected));
    }
    match compile_module_wasm(&module) {
        Ok(wasm) => pending_wasm.push(PendingWasm {
            name: name.to_string(), seed, expected, jit_val: outcome.value(), src, bytes: wasm.bytes,
        }),
        Err(e) => {
            let _ = bugs.record_classified_bug("diff", "wasm_compile_fail", &format!("{name}: {e}"), seed, &src, |c| {
                classify_wasm_i64_divergence(c, expected)
            });
        }
    }
}

// @sace-calls generate_non_decimal_ast
// @sace-calls flush_wasm_i64_batch
fn run_core_and_width_batch(rng: &mut Rng, cfg: DiffConfig, telemetry: &Telemetry, bugs: &BugRegistry) {
    let mut pending: Vec<PendingWasm> = Vec::with_capacity(10);
    for idx in 0..6 {
        let prog = generate_non_decimal_ast(rng, idx % 2 == 0);
        let src = render_ast_program(&prog);
        let expected = eval_ast_program(&prog).ok();
        run_single_i64_case(&format!("core_{idx}"), prog.seed, src, expected, cfg, bugs, &mut pending);
    }
    for idx in 0..4 {
        let seed = rng.next_u64();
        let wcase = generate_width_case(rng, seed);
        run_single_i64_case(&format!("width_{idx}"), wcase.seed, wcase.source, wcase.expected, cfg, bugs, &mut pending);
    }
    if node_available() {
        flush_wasm_i64_batch(
            &pending,
            |p, wasm_val| {
                if let Some(sig) = classify_wasm_outcome(wasm_val, p.expected, p.jit_val) {
                    let detail = format!("{}: ref={:?} jit={:?} wasm={wasm_val:?}", p.name, p.expected, p.jit_val);
                    let _ = bugs.record_classified_bug("diff", sig, &detail, p.seed, &p.src, |cand| {
                        classify_wasm_i64_divergence(cand, p.expected)
                    });
                }
            },
            |p| { let _ = bugs.record_non_source_bug("diff", "wasm_missing_result", &format!("{}: missing", p.name), p.seed, &p.src); },
            |err| { let _ = bugs.record_non_source_bug("diff", "wasm_batch_error", err, 0, ""); },
        );
    }
    telemetry.diff_programs.fetch_add(10, Ordering::Relaxed);
}

// @sace-calls parse_checked_module
fn run_float_and_decimal_step(
    rng: &mut Rng, cfg: DiffConfig, rt_cache: &mut AotRtCache, telemetry: &Telemetry, bugs: &BugRegistry, iter_num: u64,
) {
    let fseed = rng.next_u64();
    let fcase = generate_float_case(rng, fseed);
    if let Some(m) = parse_checked_module(&fcase.source) {
        match compile_module_native(&m) {
            Ok(jit) => {
                let got_bits = jit.call_f64("entryFloat", &[]).map(f64::to_bits).ok();
                if got_bits != Some(fcase.expected_bits) {
                    let _ = bugs.record_non_source_bug(
                        "diff", "float_jit_mismatch", &format!("expected bits {:016x}, got {got_bits:?}", fcase.expected_bits),
                        fcase.seed, &fcase.source,
                    );
                }
            }
            Err(e) => { let _ = bugs.record_non_source_bug("diff", "float_jit_compile", &format!("{e}"), fcase.seed, &fcase.source); }
        }
        if node_available()
            && let Ok(wasm) = compile_module_wasm(&m)
            && let Ok(map) = run_wasm_f64_batch(&[("f0", "entryFloat", wasm.bytes.as_slice())])
            && map.get("f0").copied().flatten() != Some(fcase.expected_bits)
        {
            let _ = bugs.record_non_source_bug(
                "diff", "float_wasm_mismatch", &format!("expected {:016x}, wasm={:?}", fcase.expected_bits, map.get("f0")),
                fcase.seed, &fcase.source,
            );
        }
        telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
    }
    match verify_decimal_oracle_batch(rng, 48) {
        Ok(ops) => { telemetry.decimal_ops.fetch_add(ops, Ordering::Relaxed); }
        Err((sig, detail)) => { let _ = bugs.record_non_source_bug("decimal", &sig, &detail, rng.next_u64(), &detail); }
    }
    run_decimal_diff_case(rng, cfg, rt_cache, telemetry, bugs, iter_num);
}

pub fn run_diff_step(
    rng: &mut Rng, cfg: DiffConfig, rt_cache: &mut AotRtCache, telemetry: &Telemetry, bugs: &BugRegistry, iter_num: u64,
) {
    run_core_and_width_batch(rng, cfg, telemetry, bugs);
    run_float_and_decimal_step(rng, cfg, rt_cache, telemetry, bugs, iter_num);
    run_rich_and_negative_step(rng, cfg, rt_cache, telemetry, bugs, iter_num);
    crate::diff_ast::run_ast_diff_step(rng, cfg, rt_cache, telemetry, bugs, iter_num);
    crate::diff_heap_ast::run_heap_ast_step(rng, cfg, rt_cache, telemetry, bugs, iter_num);
    if cfg.run_emit {
        run_emit_step(rng, telemetry, bugs, iter_num.is_multiple_of(8));
    }
}

pub fn run_diff_worker(
    seed: u64, cfg: DiffConfig, telemetry: Arc<Telemetry>, bugs: Arc<BugRegistry>, stop: Arc<AtomicBool>,
) {
    let mut rng = Rng::new(seed);
    let mut rt_cache = AotRtCache::new();
    let mut iter = 0u64;
    while !stop.load(Ordering::Acquire) {
        run_diff_step(&mut rng, cfg, &mut rt_cache, &telemetry, &bugs, iter);
        iter = iter.wrapping_add(1);
    }
}
