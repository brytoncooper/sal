//! Wave 1 differential runners: Decimal128 (JIT/WASM/AOT), nested Record/Choice parity,
//! scalar `edit` parity across Ref/JIT/WASM/AOT/C11/Rust/Swift, and WGSL GPU checks.

use crate::diff::{
    DiffConfig, JitCallOutcome, classify_jit_outcome, classify_wasm_outcome, map_jit_result,
    verify_leak_clean,
};
use crate::diff_emit::{
    EmitCheckKind, classify_emit_failure, verify_scalar_edit_emit_targets,
    verify_wgsl_supported_target,
};
use crate::diff_exec::{
    AotRtCache, AotVerifyError, node_available, run_wasm_i64_batch, verify_aot_decimal_binary,
    verify_aot_i64_binary, verify_aot_i64_with_rt_binary,
};
use crate::gen_numeric::generate_decimal_case;
use crate::gen_rich::RichJitCase;
use crate::gen_wave1::{
    generate_scalar_edit_case, generate_wgsl_illegal_case, generate_wgsl_supported_case,
};
use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sal_codegen::runtime::sal_rt_dec_mark;
use sal_codegen::wasm::run_wasm_with_runtime;
use sal_codegen::{
    EmitError, EmitTarget, WasmError, compile_module_native, compile_module_object,
    compile_module_wasm, emit_module,
};
use sal_core::ast::{Item, Module, TypeExpr};
use sal_core::{check_module, parse_module};
use std::sync::atomic::Ordering;

fn is_int_type(m: &Module, ty: &TypeExpr) -> bool {
    let mut cur = ty;
    for _ in 0..8 {
        match cur {
            TypeExpr::Named(n) if n == "Int" => return true,
            TypeExpr::Named(n) => {
                let Some(next) = m.items.iter().find_map(|it| match it {
                    Item::Unit(u) if u.name == *n => Some(&u.base),
                    _ => None,
                }) else { return false };
                cur = next;
            }
            _ => return false,
        }
    }
    false
}

fn parse_checked_int_entry(src: &str) -> Option<Module> {
    let m = parse_module(src).ok()?;
    check_module(&m).ok()?;
    let ok = m.items.iter().any(|it| {
        matches!(it, Item::Fn(f) if f.sig.name == "entry" && f.sig.params.is_empty() && is_int_type(&m, &f.sig.ret))
    });
    ok.then_some(m)
}

#[must_use]
pub fn has_int_entry(src: &str) -> bool {
    parse_checked_int_entry(src).is_some()
}

fn eval_live_jit_i64(m: &Module) -> Option<i64> {
    compile_module_native(m).ok()?.call_i64("entry", &[]).ok()
}

#[must_use]
pub fn classify_live_jit_i64_failure(src: &str, use_wasm_rt: bool) -> Option<String> {
    let m = parse_checked_int_entry(src)?;
    let Ok(jit) = compile_module_native(&m) else { return Some("jit_compile_fail".to_string()) };
    let outcome = map_jit_result(jit.call_i64("entry", &[]));
    match outcome {
        JitCallOutcome::FunctionNotFound => return Some("jit_function_not_found".to_string()),
        JitCallOutcome::OtherJitError => return Some("jit_call_error".to_string()),
        JitCallOutcome::Value(_) | JitCallOutcome::RuntimeTrap => {}
    }
    if !node_available() { return None; }
    let wasm = compile_module_wasm(&m).ok()?;
    let wasm_oracle = if use_wasm_rt {
        match run_wasm_with_runtime(&wasm.bytes, "entry", &[]) {
            Ok(v) => Some(v),
            Err(WasmError::Trap { .. }) => None,
            Err(_) => return None,
        }
    } else {
        *run_wasm_i64_batch(&[("c", "entry", wasm.bytes.as_slice())]).ok()?.get("c")?
    };
    classify_jit_outcome(outcome, wasm_oracle).map(ToString::to_string)
}

#[must_use]
pub fn classify_live_wasm_i64_failure(src: &str, use_wasm_rt: bool, expected_sig: &str) -> Option<String> {
    let m = parse_checked_int_entry(src)?;
    let Ok(wasm) = compile_module_wasm(&m) else { return Some("wasm_compile".to_string()) };
    let jit = compile_module_native(&m).ok()?;
    let jit_val = match map_jit_result(jit.call_i64("entry", &[])) {
        JitCallOutcome::Value(v) => Some(v),
        JitCallOutcome::RuntimeTrap => None,
        JitCallOutcome::FunctionNotFound | JitCallOutcome::OtherJitError => return None,
    };
    let wasm_val = if use_wasm_rt {
        match run_wasm_with_runtime(&wasm.bytes, "entry", &[]) {
            Ok(v) => Some(v),
            Err(WasmError::Trap { .. }) => None,
            Err(_) => return Some("wasm_exec".to_string()),
        }
    } else {
        let Ok(map) = run_wasm_i64_batch(&[("c", "entry", wasm.bytes.as_slice())]) else {
            return Some("wasm_exec".to_string());
        };
        *map.get("c")?
    };
    if wasm_val == jit_val { return None; }
    if expected_sig == "wasm_jit_mismatch" { return Some("wasm_jit_mismatch".to_string()); }
    classify_wasm_outcome(wasm_val, jit_val, jit_val).map(ToString::to_string)
}

#[must_use]
pub fn classify_live_emit_failure(src: &str, run_compilers: bool, kind: EmitCheckKind) -> Option<String> {
    if !has_int_entry(src) { return None; }
    let m = parse_checked_int_entry(src)?;
    let live_expected = if run_compilers { eval_live_jit_i64(&m)? } else { 0 };
    classify_emit_failure(src, live_expected, run_compilers, kind)
}

pub fn classify_aot_i64_failure(src: &str, _expected: i64, tag: &str) -> Option<String> {
    let m = parse_checked_int_entry(src)?;
    let Ok(art) = compile_module_object(&m) else { return Some("aot_compile_fail".to_string()) };
    let live_expected = eval_live_jit_i64(&m)?;
    verify_aot_i64_binary(&art.object_bytes, live_expected, tag).err().map(|e| e.sig.to_string())
}

pub fn classify_aot_rt_i64_failure(src: &str, _expected: i64, tag: &str) -> Option<String> {
    let m = parse_checked_int_entry(src)?;
    let Ok(art) = compile_module_object(&m) else { return Some("aot_compile_fail".to_string()) };
    let live_expected = eval_live_jit_i64(&m)?;
    let mut cache = AotRtCache::new();
    verify_aot_i64_with_rt_binary(&art.object_bytes, live_expected, &mut cache, tag).err().map(|e| e.sig.to_string())
}

pub fn classify_decimal_jit_failure(src: &str, _exp_m: i64, _exp_s: i64, _exp_lt: i64) -> Option<String> {
    if !node_available() { return None; }
    let m = parse_module(src).ok()?;
    check_module(&m).ok()?;
    let has_all = ["evalMantissa", "evalScale", "evalEq", "evalLt"].iter().all(|name| {
        m.items.iter().any(|it| {
            matches!(it, Item::Fn(f) if f.sig.name == *name && f.sig.params.is_empty() && is_int_type(&m, &f.sig.ret))
        })
    });
    if !has_all { return None; }
    let jit = compile_module_native(&m).ok()?;
    let wasm = compile_module_wasm(&m).ok()?;
    let jit_vals = (
        jit.call_i64("evalMantissa", &[]).ok()?, jit.call_i64("evalScale", &[]).ok()?,
        jit.call_i64("evalEq", &[]).ok()?, jit.call_i64("evalLt", &[]).ok()?,
    );
    let wasm_vals = (
        run_wasm_with_runtime(&wasm.bytes, "evalMantissa", &[]).ok()?,
        run_wasm_with_runtime(&wasm.bytes, "evalScale", &[]).ok()?,
        run_wasm_with_runtime(&wasm.bytes, "evalEq", &[]).ok()?,
        run_wasm_with_runtime(&wasm.bytes, "evalLt", &[]).ok()?,
    );
    (jit_vals != wasm_vals).then(|| "decimal_jit_mismatch".to_string())
}

pub fn classify_decimal_wasm_failure(src: &str, exp_m: i64, exp_s: i64, exp_lt: i64) -> Option<String> {
    classify_decimal_jit_failure(src, exp_m, exp_s, exp_lt).map(|_| "decimal_wasm_mismatch".to_string())
}

pub fn classify_wasm_rt_i64_failure(src: &str, _expected: i64) -> Option<String> {
    let m = parse_checked_int_entry(src)?;
    let Ok(wasm) = compile_module_wasm(&m) else { return Some("scalar_edit_wasm_compile".to_string()) };
    let live_expected = eval_live_jit_i64(&m)?;
    match run_wasm_with_runtime(&wasm.bytes, "entry", &[]) {
        Ok(v) if v != live_expected => Some("scalar_edit_wasm_mismatch".to_string()),
        Ok(_) => None,
        Err(WasmError::Trap { .. }) => Some("scalar_edit_wasm_trap".to_string()),
        Err(_) => Some("scalar_edit_wasm_exec".to_string()),
    }
}

pub fn record_aot_error<F>(bugs: &BugRegistry, err: &AotVerifyError, seed: u64, src: &str, classify: F)
where
    F: Fn(&str) -> Option<String>,
{
    if err.sig == "aot_missing_cc" {
        let _ = bugs.record_non_source_bug("aot", err.sig, &err.detail, seed, src);
    } else {
        let _ = bugs.record_classified_bug("aot", err.sig, &err.detail, seed, src, classify);
    }
}

/// Execute a seeded `Decimal128` case across JIT, WASM, and AOT, verifying parity and zero leaks.
pub fn run_decimal_diff_case(
    rng: &mut Rng, cfg: DiffConfig, rt_cache: &mut AotRtCache, telemetry: &Telemetry, bugs: &BugRegistry, iter_num: u64,
) {
    let dseed = rng.next_u64();
    let dcase = generate_decimal_case(rng, dseed);
    let Ok(m) = parse_module(&dcase.source) else { return };
    if check_module(&m).is_err() { return; }
    if let Ok(jit) = compile_module_native(&m) {
        let mark = sal_rt_dec_mark();
        let (gm, gs, geq, glt) = (
            jit.call_i64("evalMantissa", &[]).ok(), jit.call_i64("evalScale", &[]).ok(),
            jit.call_i64("evalEq", &[]).ok(), jit.call_i64("evalLt", &[]).ok(),
        );
        verify_leak_clean(mark, cfg.check_global_leaks, "decimal", dcase.seed, &dcase.source, bugs);
        if gm != Some(dcase.expected_mantissa) || gs != Some(dcase.expected_scale)
            || geq != Some(1) || glt != Some(dcase.expected_lt)
        {
            let detail = format!("expected ({}, {}, 1, {}) got ({gm:?}, {gs:?}, {geq:?}, {glt:?})", dcase.expected_mantissa, dcase.expected_scale, dcase.expected_lt);
            let _ = bugs.record_classified_bug("decimal", "decimal_jit_mismatch", &detail, dcase.seed, &dcase.source, |c| {
                classify_decimal_jit_failure(c, dcase.expected_mantissa, dcase.expected_scale, dcase.expected_lt)
            });
        }
    }
    if node_available() {
        match compile_module_wasm(&m) {
            Ok(wasm) => {
                let mark = sal_rt_dec_mark();
                let (wm, ws, weq, wlt) = (
                    run_wasm_with_runtime(&wasm.bytes, "evalMantissa", &[]).ok(),
                    run_wasm_with_runtime(&wasm.bytes, "evalScale", &[]).ok(),
                    run_wasm_with_runtime(&wasm.bytes, "evalEq", &[]).ok(),
                    run_wasm_with_runtime(&wasm.bytes, "evalLt", &[]).ok(),
                );
                verify_leak_clean(mark, cfg.check_global_leaks, "decimal", dcase.seed, &dcase.source, bugs);
                if wm != Some(dcase.expected_mantissa) || ws != Some(dcase.expected_scale)
                    || weq != Some(1) || wlt != Some(dcase.expected_lt)
                {
                    let detail = format!("expected ({}, {}, 1, {}) wasm=({wm:?}, {ws:?}, {weq:?}, {wlt:?})", dcase.expected_mantissa, dcase.expected_scale, dcase.expected_lt);
                    let _ = bugs.record_classified_bug("decimal", "decimal_wasm_mismatch", &detail, dcase.seed, &dcase.source, |c| {
                        classify_decimal_wasm_failure(c, dcase.expected_mantissa, dcase.expected_scale, dcase.expected_lt)
                    });
                }
            }
            Err(e) => { let _ = bugs.record_non_source_bug("decimal", "decimal_wasm_compile", &format!("{e}"), dcase.seed, &dcase.source); }
        }
    }
    if cfg.run_aot && iter_num.is_multiple_of(8) {
        match compile_module_object(&m) {
            Ok(art) => match verify_aot_decimal_binary(&art.object_bytes, dcase.expected_mantissa, dcase.expected_scale, dcase.expected_lt, rt_cache, "dec_diff") {
                Ok(()) => { telemetry.aot_binaries.fetch_add(1, Ordering::Relaxed); }
                Err(e) => { let _ = bugs.record_non_source_bug("aot", e.sig, &e.detail, dcase.seed, &dcase.source); }
            },
            Err(e) => { let _ = bugs.record_non_source_bug("aot", "decimal_aot_compile_fail", &format!("{e}"), dcase.seed, &dcase.source); }
        }
    }
    telemetry.decimal_ops.fetch_add(12, Ordering::Relaxed);
    telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
}

/// Run a Record/Choice/nested-aggregate case across `Ref == JIT == WASM == AOT`.
pub fn run_agg_parity_case(
    tag: &str, rcase: &RichJitCase, cfg: DiffConfig, telemetry: &Telemetry, bugs: &BugRegistry, run_aot_now: bool,
) {
    let Ok(m) = parse_module(&rcase.source) else { return };
    if check_module(&m).is_err() { return; }
    let mark = sal_rt_dec_mark();
    let mut jit_val = None;
    if let Ok(jit) = compile_module_native(&m) {
        let outcome = map_jit_result(jit.call_i64("entry", &[]));
        verify_leak_clean(mark, cfg.check_global_leaks, "diff", rcase.seed, &rcase.source, bugs);
        if let JitCallOutcome::Value(v) = outcome { jit_val = Some(v); }
        if let Some(sig) = classify_jit_outcome(outcome, Some(rcase.expected)) {
            let full_sig = format!("{tag}_{sig}");
            let detail = format!("expected {}, got {outcome:?}", rcase.expected);
            let _ = bugs.record_classified_bug("diff", &full_sig, &detail, rcase.seed, &rcase.source, |c| {
                classify_live_jit_i64_failure(c, false).map(|s| format!("{tag}_{s}"))
            });
        }
    }
    if node_available() {
        match compile_module_wasm(&m) {
            Ok(wasm) => match run_wasm_i64_batch(&[(tag, "entry", wasm.bytes.as_slice())]) {
                Ok(map) => {
                    let wasm_val = map.get(tag).copied().flatten();
                    if let Some(sig) = classify_wasm_outcome(wasm_val, Some(rcase.expected), jit_val) {
                        let full_sig = format!("{tag}_{sig}");
                        let detail = format!("expected {}, wasm={wasm_val:?}", rcase.expected);
                        let _ = bugs.record_classified_bug("diff", &full_sig, &detail, rcase.seed, &rcase.source, |c| {
                            classify_live_wasm_i64_failure(c, false, sig).map(|s| format!("{tag}_{s}"))
                        });
                    }
                }
                Err(e) => { let _ = bugs.record_non_source_bug("diff", &format!("{tag}_wasm_exec"), &e, rcase.seed, &rcase.source); }
            },
            Err(e) => { let _ = bugs.record_non_source_bug("diff", &format!("{tag}_wasm_compile"), &format!("{e}"), rcase.seed, &rcase.source); }
        }
    }
    if cfg.run_aot && run_aot_now {
        match compile_module_object(&m) {
            Ok(art) => match verify_aot_i64_binary(&art.object_bytes, rcase.expected, tag) {
                Ok(()) => { telemetry.aot_binaries.fetch_add(1, Ordering::Relaxed); }
                Err(e) => record_aot_error(bugs, &e, rcase.seed, &rcase.source, |c| classify_aot_i64_failure(c, rcase.expected, "shrink_aot")),
            },
            Err(e) => {
                let _ = bugs.record_classified_bug("aot", "aot_compile_fail", &format!("{e}"), rcase.seed, &rcase.source, |c| {
                    classify_aot_i64_failure(c, rcase.expected, "shrink_aot")
                });
            }
        }
    }
    telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
}

/// Verify scalar `edit` (`Int`, `Decimal`, nested record field) across `Ref == JIT == WASM == AOT == C11 == Rust == Swift`.
pub fn run_scalar_edit_parity_case(
    rng: &mut Rng, cfg: DiffConfig, rt_cache: &mut AotRtCache, telemetry: &Telemetry, bugs: &BugRegistry, run_heavy: bool,
) {
    let seed = rng.next_u64();
    let scase = generate_scalar_edit_case(rng, seed);
    let Ok(m) = parse_module(&scase.source) else { return };
    if check_module(&m).is_err() { return; }
    let mark = sal_rt_dec_mark();
    match compile_module_native(&m) {
        Ok(jit) => {
            let outcome = map_jit_result(jit.call_i64("entry", &[]));
            verify_leak_clean(mark, cfg.check_global_leaks, "diff", scase.seed, &scase.source, bugs);
            if let Some(sig) = classify_jit_outcome(outcome, Some(scase.expected)) {
                let full_sig = format!("scalar_edit_{sig}");
                let detail = format!("scalar edit expected {}, got {outcome:?}", scase.expected);
                let _ = bugs.record_classified_bug("diff", &full_sig, &detail, scase.seed, &scase.source, |c| {
                    classify_live_jit_i64_failure(c, true).map(|s| format!("scalar_edit_{s}"))
                });
            }
        }
        Err(e) => {
            let _ = bugs.record_classified_bug("diff", "scalar_edit_jit_compile_fail", &format!("{e}"), scase.seed, &scase.source, |c| {
                classify_live_jit_i64_failure(c, true).map(|s| format!("scalar_edit_{s}"))
            });
        }
    }
    if node_available() {
        match compile_module_wasm(&m) {
            Ok(wasm) => {
                let wmark = sal_rt_dec_mark();
                let res = run_wasm_with_runtime(&wasm.bytes, "entry", &[]);
                verify_leak_clean(wmark, cfg.check_global_leaks, "diff", scase.seed, &scase.source, bugs);
                match res {
                    Ok(v) if v == scase.expected => {}
                    Ok(v) => {
                        let detail = format!("scalar edit expected {}, wasm={v}", scase.expected);
                        let _ = bugs.record_classified_bug("diff", "scalar_edit_wasm_mismatch", &detail, scase.seed, &scase.source, |c| {
                            classify_wasm_rt_i64_failure(c, scase.expected)
                        });
                    }
                    Err(WasmError::Trap { message, .. }) => {
                        let _ = bugs.record_classified_bug("diff", "scalar_edit_wasm_trap", &message, scase.seed, &scase.source, |c| {
                            classify_wasm_rt_i64_failure(c, scase.expected)
                        });
                    }
                    Err(e) => {
                        let _ = bugs.record_classified_bug("diff", "scalar_edit_wasm_exec", &format!("{e}"), scase.seed, &scase.source, |c| {
                            classify_wasm_rt_i64_failure(c, scase.expected)
                        });
                    }
                }
            }
            Err(e) => {
                let _ = bugs.record_classified_bug("diff", "scalar_edit_wasm_compile", &format!("{e}"), scase.seed, &scase.source, |c| {
                    classify_wasm_rt_i64_failure(c, scase.expected)
                });
            }
        }
    }
    if cfg.run_aot && run_heavy {
        match compile_module_object(&m) {
            Ok(art) => match verify_aot_i64_with_rt_binary(&art.object_bytes, scase.expected, rt_cache, "scalar_edit_aot") {
                Ok(()) => { telemetry.aot_binaries.fetch_add(1, Ordering::Relaxed); }
                Err(e) => record_aot_error(bugs, &e, scase.seed, &scase.source, |c| classify_aot_rt_i64_failure(c, scase.expected, "shrink_se_aot")),
            },
            Err(e) => {
                let _ = bugs.record_classified_bug("aot", "aot_compile_fail", &format!("{e}"), scase.seed, &scase.source, |c| {
                    classify_aot_rt_i64_failure(c, scase.expected, "shrink_se_aot")
                });
            }
        }
    }
    if cfg.run_emit {
        match verify_scalar_edit_emit_targets(&m, scase.expected, run_heavy, "scalar_edit_emit") {
            Ok(count) => { telemetry.emit_checks.fetch_add(count, Ordering::Relaxed); }
            Err((sig, detail)) => {
                let _ = bugs.record_classified_bug("emit", &sig, &detail, scase.seed, &scase.source, |c| {
                    classify_live_emit_failure(c, run_heavy, EmitCheckKind::ScalarEditTargets)
                });
            }
        }
    }
    telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
}

/// Exercise `EmitTarget::Wgsl` on valid GPU kernels and GPU-illegal fail-closed negative cases.
pub fn run_wgsl_emit_checks(rng: &mut Rng, seed: u64, telemetry: &Telemetry, bugs: &BugRegistry) {
    let wseed = rng.next_u64();
    let wcase = generate_wgsl_supported_case(rng, wseed);
    if let Ok(m) = parse_module(&wcase.source) && check_module(&m).is_ok() {
        match verify_wgsl_supported_target(&m) {
            Ok(count) => { telemetry.emit_checks.fetch_add(count, Ordering::Relaxed); }
            Err((sig, detail)) => { let _ = bugs.record_non_source_bug("emit", &sig, &detail, wcase.seed, &wcase.source); }
        }
    }
    let wbad = generate_wgsl_illegal_case(rng);
    if let Ok(m) = parse_module(&wbad.source) && check_module(&m).is_ok() {
        match emit_module(&m, EmitTarget::Wgsl) {
            Err(EmitError::Unsupported { target: "wgsl", .. }) => { telemetry.emit_checks.fetch_add(1, Ordering::Relaxed); }
            Ok(out) => {
                let _ = bugs.record_non_source_bug(
                    "emit", &format!("wgsl_accepted_{}", wbad.label),
                    &format!("WGSL accepted GPU-illegal module ({} bytes)", out.len()), seed, &wbad.source,
                );
            }
            Err(other) => { let _ = bugs.record_non_source_bug("emit", "wgsl_wrong_error", &format!("{other}"), seed, &wbad.source); }
        }
    }
}
