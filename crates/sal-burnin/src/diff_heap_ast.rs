//! Differential & leak-free execution runner for random heap-runtime (`String`, `Bytes`,
//! CoW `List`/`Map`, generational `Pool`) and `Secret<T>`/`must` AST fuzz cases.

use crate::diff::{DiffConfig, JitCallOutcome, classify_jit_outcome, map_jit_result};
use crate::diff_exec::node_available;
use crate::gen_heap_ast::{
    HeapAstCase, HeapAstFamily, NegativeSecretMustCase, generate_heap_ast_case,
    generate_negative_secret_must_case,
};
use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sal_codegen::runtime::sal_rt_live_allocations;
use sal_codegen::wasm::run_wasm_with_runtime;
use sal_codegen::{WasmError, compile_module_native, compile_module_wasm};
use sal_core::{Module, check_module, parse_module};
use std::sync::atomic::Ordering;

fn family_tag(family: HeapAstFamily) -> &'static str {
    match family {
        HeapAstFamily::StringBytes => "str_bytes",
        HeapAstFamily::CowListMap => "cow_list_map",
        HeapAstFamily::GenPool => "gen_pool",
        HeapAstFamily::ValidSecretMust => "secret_must",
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
/// Cranelift JIT (plus zero-leak check), and WASM 1.0 where supported.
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

/// Burn-in step executed inside `run_diff_step`: runs 1 rotating valid heap/`Secret`/`must` case
/// and 1 adversarial negative `Secret`/`must` case.
pub fn run_heap_ast_step(
    rng: &mut Rng,
    cfg: DiffConfig,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
    iter_num: u64,
) {
    let family = match iter_num % 4 {
        0 => HeapAstFamily::StringBytes,
        1 => HeapAstFamily::CowListMap,
        2 => HeapAstFamily::GenPool,
        _ => HeapAstFamily::ValidSecretMust,
    };
    let vseed = rng.next_u64();
    let valid = generate_heap_ast_case(rng, vseed, family);
    let _ = verify_valid_heap_ast_case(&valid, cfg, telemetry, bugs);

    let nseed = rng.next_u64();
    let neg = generate_negative_secret_must_case(rng, nseed);
    let _ = verify_negative_secret_must_case(&neg, telemetry, bugs);
}
