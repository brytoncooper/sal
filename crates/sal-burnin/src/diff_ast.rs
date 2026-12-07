//! Differential runner for recursive random Rich-SAL ASTs and random WGSL GPU kernels.

#[path = "diff_lean.rs"]
mod diff_lean;

pub use diff_lean::run_lean_numeric_parity_sample;

use crate::diff::{
    DiffConfig, JitCallOutcome, classify_jit_outcome, classify_wasm_outcome, map_jit_result,
    verify_leak_clean,
};
use crate::diff_emit::{
    EmitCheckKind, validate_wgsl_parity, verify_emitted_host_targets,
    verify_scalar_edit_emit_targets,
};
use crate::diff_exec::{
    AotRtCache, node_available, run_wasm_i64_batch, verify_aot_i64_binary,
    verify_aot_i64_with_rt_binary,
};
use crate::diff_wave1::{
    classify_aot_i64_failure, classify_aot_rt_i64_failure, classify_live_emit_failure,
    classify_live_jit_i64_failure, classify_live_wasm_i64_failure, record_aot_error,
};
use crate::gen_ast::{AstProgram, generate_ast_program, render_ast_program};
use crate::gen_ast_eval::eval_ast_program;
use crate::gen_wgsl_ast::{generate_wgsl_ast_case, generate_wgsl_illegal_ast};
use crate::rng::Rng;
use crate::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_sal_int_entry};
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sal_codegen::runtime::{sal_rt_dec_mark, sal_rt_live_allocations};
use sal_codegen::wasm::run_wasm_with_runtime;
use sal_codegen::{
    EmitError, EmitTarget, WasmError, compile_module_native, compile_module_object,
    compile_module_wasm, emit_module,
};
use sal_core::{Module, check_module, parse_module};
use std::sync::atomic::Ordering;

struct PendingWasm {
    id: String,
    seed: u64,
    src: String,
    expected: Option<i64>,
    jit_val: Option<i64>,
    bytes: Vec<u8>,
}

struct PendingEmit {
    seed: u64,
    has_scalar_edit: bool,
    src: String,
    exp: i64,
}

fn eval_ast_jit(
    m: &Module,
    prog: &AstProgram,
    src: &str,
    expected: Option<i64>,
    cfg: DiffConfig,
    bugs: &BugRegistry,
) -> Option<Option<i64>> {
    match compile_module_native(m) {
        Ok(jit) => {
            let mark = sal_rt_dec_mark();
            let outcome = map_jit_result(jit.call_i64("entry", &[]));
            verify_leak_clean(mark, cfg.check_global_leaks, "diff", prog.seed, src, bugs);
            if prog.use_decimal && cfg.check_global_leaks {
                let live = sal_rt_live_allocations();
                if live != 0 {
                    let _ = bugs.record_non_source_bug(
                        "diff",
                        "ast_decimal_live_leak",
                        &format!("sal_rt_live_allocations() == {live} after Decimal AST call"),
                        prog.seed,
                        src,
                    );
                }
            }
            let jit_val = match outcome {
                JitCallOutcome::Value(v) => Some(v),
                _ => None,
            };
            if let Some(sig) = classify_jit_outcome(outcome, expected) {
                let full = format!("ast_{sig}");
                let detail = format!("ref={expected:?} jit={outcome:?}");
                let _ = bugs.record_classified_bug("diff", &full, &detail, prog.seed, src, |c| {
                    classify_live_jit_i64_failure(c, prog.use_decimal).map(|s| format!("ast_{s}"))
                });
            }
            Some(jit_val)
        }
        Err(e) => {
            let _ = bugs.record_classified_bug("diff", "ast_jit_compile_fail", &format!("{e}"), prog.seed, src, |c| {
                classify_live_jit_i64_failure(c, prog.use_decimal).map(|s| format!("ast_{s}"))
            });
            None
        }
    }
}

fn check_wasm_result(
    use_decimal: bool,
    seed: u64,
    src: &str,
    expected: Option<i64>,
    jit_val: Option<i64>,
    wasm_val: Option<i64>,
    bugs: &BugRegistry,
) {
    if let Some(sig) = classify_wasm_outcome(wasm_val, expected, jit_val) {
        let full = format!("ast_{sig}");
        let detail = format!("ref={expected:?} jit={jit_val:?} wasm={wasm_val:?}");
        let _ = bugs.record_classified_bug("diff", &full, &detail, seed, src, |c| {
            classify_live_wasm_i64_failure(c, use_decimal, sig).map(|s| format!("ast_{s}"))
        });
    }
}

fn verify_wasm_decimal(
    p: &PendingWasm,
    check_global: bool,
    bugs: &BugRegistry,
) {
    let wmark = sal_rt_dec_mark();
    let res = run_wasm_with_runtime(&p.bytes, "entry", &[]);
    verify_leak_clean(wmark, check_global, "diff", p.seed, &p.src, bugs);
    let wasm_val = match res {
        Ok(v) => Some(v),
        Err(WasmError::Trap { .. }) => None,
        Err(e) => {
            let _ = bugs.record_classified_bug("diff", "ast_wasm_exec", &format!("{e}"), p.seed, &p.src, |c| {
                classify_live_wasm_i64_failure(c, true, "wasm_exec").map(|s| format!("ast_{s}"))
            });
            return;
        }
    };
    check_wasm_result(true, p.seed, &p.src, p.expected, p.jit_val, wasm_val, bugs);
}

fn flush_wasm_batch(pending: &[PendingWasm], bugs: &BugRegistry) {
    if pending.is_empty() {
        return;
    }
    let refs: Vec<(&str, &str, &[u8])> = pending
        .iter()
        .map(|p| (p.id.as_str(), "entry", p.bytes.as_slice()))
        .collect();
    match run_wasm_i64_batch(&refs) {
        Ok(map) => {
            for p in pending {
                match map.get(&p.id) {
                    Some(&wasm_val) => check_wasm_result(false, p.seed, &p.src, p.expected, p.jit_val, wasm_val, bugs),
                    None => {
                        let _ = bugs.record_non_source_bug("diff", "ast_wasm_missing", "missing WASM result", p.seed, &p.src);
                    }
                }
            }
        }
        Err(e) => {
            if let Some(first) = pending.first() {
                let _ = bugs.record_non_source_bug("diff", "ast_wasm_batch_err", &e, first.seed, &first.src);
            }
        }
    }
}

fn verify_aot_ast(
    m: &Module,
    prog: &AstProgram,
    src: &str,
    exp: i64,
    rt_cache: &mut AotRtCache,
    (telemetry, bugs): (&Telemetry, &BugRegistry),
) {
    match compile_module_object(m) {
        Ok(art) => {
            let res = if prog.use_decimal {
                verify_aot_i64_with_rt_binary(&art.object_bytes, exp, rt_cache, "ast_aot_rt")
            } else {
                verify_aot_i64_binary(&art.object_bytes, exp, "ast_aot")
            };
            match res {
                Ok(()) => { telemetry.aot_binaries.fetch_add(1, Ordering::Relaxed); }
                Err(e) => record_aot_error(bugs, &e, prog.seed, src, |c| {
                    if prog.use_decimal { classify_aot_rt_i64_failure(c, exp, "shrink_ast_rt") }
                    else { classify_aot_i64_failure(c, exp, "shrink_ast") }
                }),
            }
        }
        Err(e) => {
            let _ = bugs.record_non_source_bug("aot", "ast_aot_compile_fail", &format!("{e}"), prog.seed, src);
        }
    }
}

fn run_pending_emit(item: &PendingEmit, telemetry: &Telemetry, bugs: &BugRegistry) {
    let Ok(m) = parse_module(&item.src) else { return };
    if check_module(&m).is_err() {
        return;
    }
    let (kind, res) = if item.has_scalar_edit {
        (EmitCheckKind::ScalarEditTargets, verify_scalar_edit_emit_targets(&m, item.exp, true, "ast_se_emit"))
    } else {
        (EmitCheckKind::HostTargets, verify_emitted_host_targets(&m, item.exp, true, "ast_host_emit"))
    };
    match res {
        Ok(count) => { telemetry.emit_checks.fetch_add(count, Ordering::Relaxed); }
        Err((sig, detail)) => {
            let _ = bugs.record_classified_bug("emit", &format!("ast_{sig}"), &detail, item.seed, &item.src, |c| {
                classify_live_emit_failure(c, true, kind).map(|s| format!("ast_{s}"))
            });
        }
    }
}

/// Run a batch of generated `AstProgram`s across `Ref == JIT == WASM` (batching non-Decimal
/// WASM runs into one Node process, and fanning out Decimal WASM and heavy compiler checks).
pub fn run_ast_batch(
    cases: &[(AstProgram, bool)],
    cfg: DiffConfig,
    rt_cache: &mut AotRtCache,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
) {
    let mut pending_wasm = Vec::new();
    let mut pending_dec_wasm = Vec::new();
    let mut pending_emits = Vec::new();
    for (idx, (prog, run_heavy)) in cases.iter().enumerate() {
        let src = render_ast_program(prog);
        let expected = eval_ast_program(prog).ok();
        let m = match parse_module(&src) {
            Ok(m) => m,
            Err(e) => {
                let _ = bugs.record_non_source_bug("diff", "ast_gen_parse_fail", &format!("{e}"), prog.seed, &src);
                continue;
            }
        };
        if let Err(e) = check_module(&m) {
            let _ = bugs.record_non_source_bug("diff", "ast_gen_check_fail", &format!("{e}"), prog.seed, &src);
            continue;
        }
        let oracle = eval_sal_int_entry(&src);
        let agrees = match &oracle {
            Ok(EvalOutcome::Value(EvalValue::Int(value))) => expected == Some(*value),
            Ok(EvalOutcome::Fault(SalFault::Overflow | SalFault::DivByZero | SalFault::CastOverflow)) => expected.is_none(),
            _ => false,
        };
        if !agrees {
            let detail = format!("generated oracle={expected:?}, SAL interpreter={oracle:?}");
            let _ = bugs.record_non_source_bug("diff", "ast_interpreter_mismatch", &detail, prog.seed, &src);
        }
        let Some(jit_val) = eval_ast_jit(&m, prog, &src, expected, cfg, bugs) else {
            continue;
        };
        if node_available() {
            match compile_module_wasm(&m) {
                Ok(w) => {
                    let entry = PendingWasm {
                        id: format!("ast_{idx}"),
                        seed: prog.seed,
                        src: src.clone(),
                        expected,
                        jit_val,
                        bytes: w.bytes,
                    };
                    if prog.use_decimal { pending_dec_wasm.push(entry); } else { pending_wasm.push(entry); }
                }
                Err(e) => {
                    let _ = bugs.record_classified_bug("diff", "ast_wasm_compile", &format!("{e}"), prog.seed, &src, |c| {
                        classify_live_wasm_i64_failure(c, prog.use_decimal, "wasm_compile").map(|s| format!("ast_{s}"))
                    });
                }
            }
        }
        if *run_heavy && let Some(exp) = expected {
            if cfg.run_aot {
                verify_aot_ast(&m, prog, &src, exp, rt_cache, (telemetry, bugs));
            }
            if cfg.run_emit {
                pending_emits.push(PendingEmit { seed: prog.seed, has_scalar_edit: prog.has_scalar_edit, src, exp });
            }
        }
        telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
    }

    flush_wasm_batch(&pending_wasm, bugs);

    if pending_dec_wasm.len() <= 1 {
        for p in &pending_dec_wasm {
            verify_wasm_decimal(p, cfg.check_global_leaks, bugs);
        }
    } else {
        let chunk_size = pending_dec_wasm.len().div_ceil(4).max(1);
        std::thread::scope(|s| {
            for chunk in pending_dec_wasm.chunks(chunk_size) {
                s.spawn(move || {
                    for p in chunk {
                        verify_wasm_decimal(p, false, bugs);
                    }
                });
            }
        });
        if cfg.check_global_leaks {
            let live = sal_rt_live_allocations();
            if live != 0 && let Some(first) = pending_dec_wasm.first() {
                let _ = bugs.record_non_source_bug(
                    "diff",
                    "ast_wasm_decimal_live_leak",
                    &format!("sal_rt_live_allocations() == {live} after Decimal WASM batch"),
                    first.seed,
                    &first.src,
                );
            }
        }
    }

    if pending_emits.len() <= 1 {
        for item in &pending_emits {
            run_pending_emit(item, telemetry, bugs);
        }
    } else {
        let chunk_size = pending_emits.len().div_ceil(4).max(1);
        std::thread::scope(|s| {
            for chunk in pending_emits.chunks(chunk_size) {
                s.spawn(move || {
                    for item in chunk {
                        run_pending_emit(item, telemetry, bugs);
                    }
                });
            }
        });
    }
}

fn has_balanced_delims(code: &str) -> bool {
    let (mut braces, mut parens) = (0i64, 0i64);
    for ch in code.chars() {
        match ch {
            '{' => braces += 1,
            '}' => { braces -= 1; if braces < 0 { return false; } }
            '(' => parens += 1,
            ')' => { parens -= 1; if parens < 0 { return false; } }
            _ => {}
        }
    }
    braces == 0 && parens == 0
}

/// Emit a random GPU-admissible AST module to `EmitTarget::Wgsl`, verify structure,
/// and validate via `naga` when installed.
pub fn verify_wgsl_ast_module(module: &Module, expected_fns: &[String]) -> Result<u64, (String, String)> {
    let code = emit_module(module, EmitTarget::Wgsl)
        .map_err(|e| ("emit_wgsl_ast_failed".to_string(), format!("{e}")))?;
    if code.is_empty() || code.contains("/* match */") || code.contains("unsupported") {
        return Err(("emit_wgsl_ast_placeholder".to_string(), "WGSL emitted empty/placeholder output".to_string()));
    }
    if !has_balanced_delims(&code) {
        return Err(("emit_wgsl_ast_unbalanced".to_string(), "WGSL output has unbalanced braces/parens".to_string()));
    }
    for fname in expected_fns {
        let needle = format!("fn {fname}(");
        if !code.contains(&needle) {
            return Err(("emit_wgsl_ast_missing_fn".to_string(), format!("WGSL missing `{needle}`")));
        }
    }
    if let Some(entry) = expected_fns.last() {
        validate_wgsl_parity(module, &code, entry, true, "wgsl_ast")?;
    }
    Ok(1)
}

/// Exercise `EmitTarget::Wgsl` on random valid GPU AST modules and random GPU-illegal modules.
pub fn run_wgsl_ast_checks(rng: &mut Rng, telemetry: &Telemetry, bugs: &BugRegistry) {
    let wseed = rng.next_u64();
    let wcase = generate_wgsl_ast_case(rng, wseed);
    match parse_module(&wcase.source) {
        Ok(m) => match check_module(&m) {
            Ok(()) => match verify_wgsl_ast_module(&m, &wcase.expected_fns) {
                Ok(n) => { telemetry.emit_checks.fetch_add(n, Ordering::Relaxed); }
                Err((sig, detail)) => { let _ = bugs.record_non_source_bug("emit", &sig, &detail, wcase.seed, &wcase.source); }
            },
            Err(e) => { let _ = bugs.record_non_source_bug("emit", "wgsl_ast_gen_check", &format!("{e}"), wcase.seed, &wcase.source); }
        },
        Err(e) => { let _ = bugs.record_non_source_bug("emit", "wgsl_ast_gen_parse", &format!("{e}"), wcase.seed, &wcase.source); }
    }

    let bseed = rng.next_u64();
    let bcase = generate_wgsl_illegal_ast(rng, bseed);
    if let Ok(m) = parse_module(&bcase.source) && check_module(&m).is_ok() {
        match emit_module(&m, EmitTarget::Wgsl) {
            Err(EmitError::Unsupported { target: "wgsl", .. }) => {
                telemetry.emit_checks.fetch_add(1, Ordering::Relaxed);
            }
            Ok(out) => {
                let _ = bugs.record_non_source_bug(
                    "emit",
                    &format!("wgsl_ast_accepted_{}", bcase.label),
                    &format!("WGSL accepted illegal module ({} bytes)", out.len()),
                    bcase.seed,
                    &bcase.source,
                );
            }
            Err(other) => {
                let _ = bugs.record_non_source_bug("emit", "wgsl_ast_wrong_err", &format!("{other}"), bcase.seed, &bcase.source);
            }
        }
    }
}

/// Run one differential step of recursive random Rich-SAL ASTs + random WGSL GPU kernels.
pub fn run_ast_diff_step(
    rng: &mut Rng,
    cfg: DiffConfig,
    rt_cache: &mut AotRtCache,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
    iter_num: u64,
) {
    let run_heavy = iter_num.is_multiple_of(8);
    let safe_seed = rng.next_u64();
    let safe_prog = generate_ast_program(rng, safe_seed, false);
    let trap_seed = rng.next_u64();
    let trap_prog = generate_ast_program(rng, trap_seed, true);
    run_ast_batch(&[(safe_prog, run_heavy), (trap_prog, false)], cfg, rt_cache, telemetry, bugs);

    if cfg.run_emit {
        run_wgsl_ast_checks(rng, telemetry, bugs);
    }
}
