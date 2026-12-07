//! Differential & leak-free execution runner for random heap-runtime (`String`, `Bytes`,
//! CoW `List`/`Map`, generational `Pool`) and `Secret<T>`/`must` AST fuzz cases.

use crate::diff::{DiffConfig, JitCallOutcome, classify_jit_outcome, map_jit_result};
use crate::diff_emit::{EntryInput, SourceExpectation, check_source_backends};
use crate::diff_exec::{AotRtCache, cc_available, node_available, verify_aot_i64_with_rt_args};
use crate::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_checked_module_with_args, eval_sal_int_entry};
use crate::gen_heap_ast::{
    HeapAstCase, HeapAstFamily, NegativeSecretMustCase, generate_heap_ast_case,
    generate_negative_secret_must_case,
};
use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::{Telemetry, TelemetrySink};
use sal_codegen::runtime::sal_rt_live_allocations;
use sal_codegen::wasm::run_wasm_with_runtime;
use sal_codegen::{WasmError, compile_module_native, compile_module_object, compile_module_wasm};
use sal_core::{Module, check_module, parse_module};
use std::sync::atomic::Ordering;

fn family_tag(family: HeapAstFamily) -> &'static str {
    match family {
        HeapAstFamily::StringBytes => "str_bytes",
        HeapAstFamily::CowListMap => "cow_list_map",
        HeapAstFamily::GenPool => "gen_pool",
        HeapAstFamily::ValidSecretMust => "secret_must",
        HeapAstFamily::Decimal => "decimal",
    }
}

fn verify_wasm_parity(
    m: &Module,
    case: &HeapAstCase,
    jit_val: Option<i64>,
    cfg: DiffConfig,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
) -> bool {
    let tag = family_tag(case.family);
    let wasm = match compile_module_wasm(m) {
        Ok(w) => w,
        Err(e) => {
            let _ = bugs.record_non_source_bug(
                "diff",
                &format!("heap_{tag}_wasm_compile_fail"),
                &format!("{e}"),
                case.seed,
                &case.source,
            );
            return false;
        }
    };
    telemetry.wasm_runs.fetch_add(1, Ordering::Relaxed);
    let res = run_wasm_with_runtime(&wasm.bytes, "entry", &case.entry_args);
    if cfg.check_global_leaks {
        let live = sal_rt_live_allocations();
        if live != 0 {
            let _ = bugs.record_non_source_bug(
                "diff",
                &format!("heap_{tag}_wasm_live_leak"),
                &format!("sal_rt_live_allocations() == {live} after WASM call"),
                case.seed,
                &case.source,
            );
            return false;
        }
    }
    match res {
        Ok(wasm_val) => {
            if wasm_val != case.expected || Some(wasm_val) != jit_val {
                let _ = bugs.record_non_source_bug(
                    "diff",
                    &format!("heap_{tag}_wasm_mismatch"),
                    &format!("ref={} jit={jit_val:?} wasm={wasm_val}", case.expected),
                    case.seed,
                    &case.source,
                );
                return false;
            }
            true
        }
        Err(WasmError::Trap { message, .. }) => {
            let _ = bugs.record_non_source_bug(
                "diff",
                &format!("heap_{tag}_wasm_trap"),
                &format!("expected {}, WASM trapped: {message}", case.expected),
                case.seed,
                &case.source,
            );
            false
        }
        Err(e) => {
            let _ = bugs.record_non_source_bug(
                "diff",
                &format!("heap_{tag}_wasm_exec_fail"),
                &format!("{e}"),
                case.seed,
                &case.source,
            );
            false
        }
    }
}

/// Verify a single valid generated heap/Secret/`must` AST case across parser, checker,
/// the checked interpreter, Cranelift JIT and WASM 1.0 where supported.
pub fn verify_valid_heap_ast_case(
    case: &HeapAstCase,
    cfg: DiffConfig,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
) -> bool {
    let tag = family_tag(case.family);
    let m = match parse_module(&case.source) {
        Ok(m) => m,
        Err(e) => {
            let _ = bugs.record_non_source_bug(
                "diff",
                &format!("heap_{tag}_parse_fail"),
                &format!("{e}"),
                case.seed,
                &case.source,
            );
            return false;
        }
    };
    if let Err(e) = check_module(&m) {
        let _ = bugs.record_non_source_bug(
            "diff",
            &format!("heap_{tag}_check_fail"),
            &format!("{e}"),
            case.seed,
            &case.source,
        );
        return false;
    }
    let expected = if case.expected_stale {
        // The legacy Pool ABI exposes sentinel values for invalid handles.
        EvalOutcome::Fault(SalFault::StaleHandle)
    } else {
        EvalOutcome::Value(EvalValue::Int(case.expected))
    };
    let oracle = if case.entry_args.is_empty() {
        eval_sal_int_entry(&case.source)
    } else {
        let args = case.entry_args.iter().copied().map(EvalValue::Int).collect::<Vec<_>>();
        eval_checked_module_with_args(&m, "entry", &args, 100_000)
    };
    if oracle.as_ref() != Ok(&expected) {
        let _ = bugs.record_non_source_bug(
            "diff", &format!("heap_{tag}_interpreter_mismatch"),
            &format!("expected {expected:?}, interpreter gave {oracle:?}"), case.seed, &case.source,
        );
        return false;
    }
    let jit = match compile_module_native(&m) {
        Ok(j) => j,
        Err(e) => {
            let _ = bugs.record_non_source_bug(
                "diff",
                &format!("heap_{tag}_jit_compile_fail"),
                &format!("{e}"),
                case.seed,
                &case.source,
            );
            return false;
        }
    };
    let outcome = map_jit_result(jit.call_i64("entry", &case.entry_args));
    let mut ok = true;
    if cfg.check_global_leaks {
        let live = sal_rt_live_allocations();
        if live != 0 {
            let _ = bugs.record_non_source_bug(
                "diff",
                &format!("heap_{tag}_live_leak"),
                &format!("sal_rt_live_allocations() == {live} after JIT call"),
                case.seed,
                &case.source,
            );
            ok = false;
        }
    }
    if let Some(sig) = classify_jit_outcome(outcome, Some(case.expected)) {
        let _ = bugs.record_non_source_bug(
            "diff",
            &format!("heap_{tag}_{sig}"),
            &format!("ref={} jit={outcome:?}", case.expected),
            case.seed,
            &case.source,
        );
        ok = false;
    }
    let jit_val = match outcome {
        JitCallOutcome::Value(v) => Some(v),
        _ => None,
    };
    if case.wasm_supported && node_available() && !verify_wasm_parity(&m, case, jit_val, cfg, telemetry, bugs) {
        ok = false;
    }
    telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
    ok
}

/// Verify a negative `Secret<T>` or `must` program parses cleanly and is rejected by `check_module`.
pub fn verify_negative_secret_must_case(
    case: &NegativeSecretMustCase,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
) -> bool {
    telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
    let m = match parse_module(&case.source) {
        Ok(m) => m,
        Err(e) => {
            let _ = bugs.record_non_source_bug(
                "soundness",
                &format!("heap_neg_parse_fail_{}", case.label),
                &format!("{e}"),
                case.seed,
                &case.source,
            );
            return false;
        }
    };
    if check_module(&m).is_ok() {
        let _ = bugs.record_non_source_bug(
            "soundness",
            &format!("heap_neg_accepted_{}", case.label),
            &format!("checker accepted illegal {} program", case.label),
            case.seed,
            &case.source,
        );
        return false;
    }
    true
}

// @sace-calls check_source_backends
// @sace-calls verify_aot_i64_with_rt_args
/// Run the available AOT and host emitter checks for a generated heap/Decimal case.
/// Call this after `verify_valid_heap_ast_case` checks the interpreter, JIT and supported WASM.
///
/// # Errors
/// Returns parse, compile, link, execution or value mismatches.
pub fn verify_heap_host_backends(
    case: &HeapAstCase,
    cfg: DiffConfig,
    cache: &mut AotRtCache,
    telemetry: &Telemetry,
) -> Result<(), String> {
    if !cfg.run_aot && !cfg.run_emit {
        return Ok(());
    }
    let module = parse_module(&case.source).map_err(|e| e.to_string())?;
    let mut errors = Vec::new();
    if cfg.run_aot && cc_available() {
        match compile_module_object(&module).map_err(|e| e.to_string()).and_then(|object| {
            verify_aot_i64_with_rt_args(&object.object_bytes, &case.entry_args, case.expected, cache, "heap_aot")
                .map_err(|e| format!("{}: {}", e.sig, e.detail))
        }) {
            Ok(()) => { telemetry.aot_binaries.fetch_add(1, Ordering::Relaxed); }
            Err(error) => errors.push(format!("AOT: {error}")),
        }
    }
    if cfg.run_emit {
        let input = case.entry_args.first().copied().map_or(EntryInput::None, EntryInput::Scalar);
        errors.extend(check_source_backends(
            &module, input, SourceExpectation::Value(case.expected), "heap_emit", TelemetrySink::Direct(telemetry),
            |_| { telemetry.emit_checks.fetch_add(1, Ordering::Relaxed); },
        ));
    }
    if errors.is_empty() { Ok(()) } else { Err(errors.join("\n")) }
}

/// Burn-in step executed inside `run_diff_step`: runs 1 rotating valid heap/`Secret`/`must` case
/// and 1 adversarial negative `Secret`/`must` case.
pub fn run_heap_ast_step(
    rng: &mut Rng,
    cfg: DiffConfig,
    cache: &mut AotRtCache,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
    iter_num: u64,
) {
    let family = match iter_num % 5 {
        0 => HeapAstFamily::StringBytes,
        1 => HeapAstFamily::CowListMap,
        2 => HeapAstFamily::GenPool,
        3 => HeapAstFamily::ValidSecretMust,
        _ => HeapAstFamily::Decimal,
    };
    let vseed = rng.next_u64();
    let valid = generate_heap_ast_case(rng, vseed, family);
    if verify_valid_heap_ast_case(&valid, cfg, telemetry, bugs)
        && iter_num.is_multiple_of(8)
        && let Err(error) = verify_heap_host_backends(&valid, cfg, cache, telemetry)
    {
        let tag = family_tag(family);
        let _ = bugs.record_non_source_bug("diff", &format!("heap_{tag}_host_parity"), &error, valid.seed, &valid.source);
    }

    let nseed = rng.next_u64();
    let neg = generate_negative_secret_must_case(rng, nseed);
    let _ = verify_negative_secret_must_case(&neg, telemetry, bugs);
}
