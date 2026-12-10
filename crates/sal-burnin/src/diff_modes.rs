//! Rich feature, nested aggregate, scalar edit, negative soundness, multi-target emitter (incl. WGSL),
//! and AOT native ELF/Mach-O differential checks.

use crate::diff::{DiffConfig, verify_leak_clean};
use crate::diff_emit::{
    EmitCheckKind, verify_emitted_host_targets,
    verify_emitted_targets, verify_scalar_edit_emit_targets,
};
use crate::diff_exec::{
    AotRtCache, verify_aot_decimal_binary, verify_aot_i64_binary, verify_aot_i64_with_rt_binary,
};
use crate::diff_wave1::{
    classify_aot_i64_failure, classify_aot_rt_i64_failure, record_aot_error, run_agg_parity_case,
    run_scalar_edit_parity_case, run_wgsl_emit_checks,
};
use crate::gen_ast::{generate_ast_program, render_ast_program};
use crate::gen_ast_eval::eval_ast_program;
use crate::gen_numeric::generate_decimal_case;
use crate::gen_rich::{
    generate_emit_edge_case, generate_emit_supported_case, generate_emit_unsupported_case,
    generate_negative_case, generate_pool_cow_case, generate_rich_jit_case,
};
use crate::gen_wave1::{
    generate_emit_rich_host_case, generate_nested_agg_case, generate_scalar_edit_case,
};
use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sal_codegen::runtime::sal_rt_dec_mark;
use sal_codegen::{
    EmitError, EmitTarget, compile_module_native, compile_module_object, emit_module,
};
use sal_core::{check_module, parse_module};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

pub fn run_rich_and_negative_step(
    rng: &mut Rng,
    cfg: DiffConfig,
    rt_cache: &mut AotRtCache,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
    iter_num: u64,
) {
    let run_aot_now = iter_num.is_multiple_of(8);

    // 1. Record + edit + Choice + exhaustive match + as cast (Ref == JIT == WASM == AOT)
    let rseed = rng.next_u64();
    let rcase = generate_rich_jit_case(rng, rseed);
    run_agg_parity_case("rich", &rcase, cfg, telemetry, bugs, run_aot_now);

    // 2. Nested Record-in-Record + nested Choice-with-Record + nested edit (Ref == JIT == WASM == AOT)
    let nseed = rng.next_u64();
    let ncase = generate_nested_agg_case(rng, nseed);
    run_agg_parity_case("nested", &ncase, cfg, telemetry, bugs, run_aot_now);

    // 3. Scalar edit (Int, Decimal, nested record field) across Ref == JIT == WASM == AOT == C11 == Rust == Swift
    run_scalar_edit_parity_case(rng, cfg, rt_cache, telemetry, bugs, run_aot_now);

    // 4. Pool/Id + CoW List/Map zero-leak JIT check
    let pseed = rng.next_u64();
    let pcase = generate_pool_cow_case(rng, pseed);
    if let Ok(m) = parse_module(&pcase.source)
        && check_module(&m).is_ok()
        && let Ok(jit) = compile_module_native(&m)
    {
        let mark = sal_rt_dec_mark();
        let got = jit.call_i64("entry", &[]).ok();
        verify_leak_clean(mark, cfg.check_global_leaks, "diff", pcase.seed, &pcase.source, bugs);
        if got != Some(pcase.expected) {
            let _ = bugs.record_non_source_bug(
                "diff",
                "pool_cow_jit_mismatch",
                &format!("expected {}, got {got:?}", pcase.expected),
                pcase.seed,
                &pcase.source,
            );
        }
        telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
    }

    // 5. Adversarial negative soundness check (must ALWAYS fail check_module!)
    for _ in 0..2 {
        let ncase = generate_negative_case(rng);
        match parse_module(&ncase.source) {
            Ok(m) => match check_module(&m) {
                Ok(()) => {
                    let _ = bugs.record_non_source_bug(
                        "soundness",
                        &format!("negative_accepted_{}", ncase.label),
                        "Stage 0 checker accepted an unsound program!",
                        rng.next_u64(),
                        &ncase.source,
                    );
                }
                Err(err) => {
                    if !err.diagnostics.iter().any(|d| d.message.contains(ncase.expected_substr)) {
                        let _ = bugs.record_non_source_bug(
                            "soundness",
                            &format!("negative_wrong_diag_{}", ncase.label),
                            &format!("expected `{}` in {:?}", ncase.expected_substr, err.diagnostics),
                            rng.next_u64(),
                            &ncase.source,
                        );
                    }
                }
            },
            Err(e) => {
                let _ = bugs.record_non_source_bug(
                    "soundness",
                    &format!("negative_parse_{}", ncase.label),
                    &format!("{e}"),
                    0,
                    &ncase.source,
                );
            }
        }
        telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
    }
}

pub fn run_emit_step(rng: &mut Rng, telemetry: &Telemetry, bugs: &BugRegistry, run_compilers: bool) {
    let seed = rng.next_u64();
    let scase = generate_emit_supported_case(rng, seed);
    if let Ok(m) = parse_module(&scase.source)
        && check_module(&m).is_ok()
    {
        match verify_emitted_targets(&m, scase.expected, run_compilers, "emit") {
            Ok(count) => {
                telemetry.emit_checks.fetch_add(count, Ordering::Relaxed);
            }
            Err((sig, detail)) => {
                let _ = bugs.record_classified_bug("emit", &sig, &detail, scase.seed, &scase.source, |c| {
                    crate::diff_wave1::classify_live_emit_failure(c, run_compilers, EmitCheckKind::AllTargets)
                });
            }
        }
    }

    let hseed = rng.next_u64();
    let hcase = generate_emit_rich_host_case(rng, hseed);
    if let Ok(m) = parse_module(&hcase.source)
        && check_module(&m).is_ok()
    {
        match verify_emitted_host_targets(&m, hcase.expected, run_compilers, "emit_host") {
            Ok(count) => {
                telemetry.emit_checks.fetch_add(count, Ordering::Relaxed);
            }
            Err((sig, detail)) => {
                let _ = bugs.record_classified_bug("emit", &sig, &detail, hcase.seed, &hcase.source, |c| {
                    crate::diff_wave1::classify_live_emit_failure(c, run_compilers, EmitCheckKind::HostTargets)
                });
            }
        }
    }

    let eseed = rng.next_u64();
    let ecase = generate_scalar_edit_case(rng, eseed);
    if let Ok(m) = parse_module(&ecase.source)
        && check_module(&m).is_ok()
    {
        match verify_scalar_edit_emit_targets(&m, ecase.expected, run_compilers, "emit_se") {
            Ok(count) => {
                telemetry.emit_checks.fetch_add(count, Ordering::Relaxed);
            }
            Err((sig, detail)) => {
                let _ = bugs.record_classified_bug("emit", &sig, &detail, ecase.seed, &ecase.source, |c| {
                    crate::diff_wave1::classify_live_emit_failure(c, run_compilers, EmitCheckKind::ScalarEditTargets)
                });
            }
        }
    }

    run_wgsl_emit_checks(rng, seed, telemetry, bugs);

    let ucase = generate_emit_unsupported_case(rng);
    if let Ok(m) = parse_module(&ucase.source)
        && check_module(&m).is_ok()
    {
        for &target in ucase.must_reject_targets {
            match emit_module(&m, target) {
                Err(EmitError::Unsupported { .. }) => {
                    telemetry.emit_checks.fetch_add(1, Ordering::Relaxed);
                }
                Ok(out) => {
                    let _ = bugs.record_non_source_bug(
                        "emit",
                        &format!("emit_accepted_unsupported_{}_{target:?}", ucase.label),
                        &format!("expected fail-closed EmitError, emitted {} bytes", out.len()),
                        seed,
                        &ucase.source,
                    );
                }
            }
        }
    }

    let (elabel, esrc) = generate_emit_edge_case(rng);
    if let Ok(m) = parse_module(&esrc)
        && check_module(&m).is_ok()
    {
        for target in [
            EmitTarget::C,
            EmitTarget::Rust,
            EmitTarget::Swift,
            EmitTarget::Kotlin,
            EmitTarget::Js,
            EmitTarget::St,
            EmitTarget::Wgsl,
        ] {
            match emit_module(&m, target) {
                Ok(code) if !code.is_empty() && !code.contains("/* match */") && !code.contains("unsupported") => {
                    telemetry.emit_checks.fetch_add(1, Ordering::Relaxed);
                }
                Err(EmitError::Unsupported { .. }) => {
                    telemetry.emit_checks.fetch_add(1, Ordering::Relaxed);
                }
                Ok(_) => {
                    let _ = bugs.record_non_source_bug(
                        "emit",
                        &format!("emit_edge_placeholder_{elabel}_{target:?}"),
                        "emitter produced placeholder or empty output on advanced construct",
                        seed,
                        &esrc,
                    );
                }
            }
        }
    }
}

pub fn run_aot_worker(
    seed: u64,
    telemetry: Arc<Telemetry>,
    bugs: Arc<BugRegistry>,
    stop: Arc<AtomicBool>,
) {
    let mut rng = Rng::new(seed);
    let mut rt_cache = AotRtCache::new();
    let mut iter = 0u64;
    while !stop.load(Ordering::Acquire) {
        let case_seed = rng.next_u64();
        match iter % 5 {
            3 => {
                let dcase = generate_decimal_case(&mut rng, case_seed);
                if let Ok(m) = parse_module(&dcase.source) && check_module(&m).is_ok() {
                    match compile_module_object(&m) {
                        Ok(art) => match verify_aot_decimal_binary(
                            &art.object_bytes, dcase.expected_mantissa, dcase.expected_scale,
                            dcase.expected_lt, &mut rt_cache, "aot_dec",
                        ) {
                            Ok(()) => { telemetry.aot_binaries.fetch_add(1, Ordering::Relaxed); }
                            Err(e) => { let _ = bugs.record_non_source_bug("aot", e.sig, &e.detail, case_seed, &dcase.source); }
                        },
                        Err(e) => { let _ = bugs.record_non_source_bug("aot", "aot_decimal_compile_fail", &format!("{e}"), case_seed, &dcase.source); }
                    }
                }
            }
            4 => {
                let scase = generate_scalar_edit_case(&mut rng, case_seed);
                if let Ok(m) = parse_module(&scase.source) && check_module(&m).is_ok() {
                    match compile_module_object(&m) {
                        Ok(art) => match verify_aot_i64_with_rt_binary(&art.object_bytes, scase.expected, &mut rt_cache, "aot_se") {
                            Ok(()) => { telemetry.aot_binaries.fetch_add(1, Ordering::Relaxed); }
                            Err(e) => record_aot_error(&bugs, &e, case_seed, &scase.source, |c| classify_aot_rt_i64_failure(c, scase.expected, "shrink_aot_se")),
                        },
                        Err(e) => {
                            let _ = bugs.record_classified_bug("aot", "aot_compile_fail", &format!("{e}"), case_seed, &scase.source, |c| {
                                classify_aot_rt_i64_failure(c, scase.expected, "shrink_aot_se")
                            });
                        }
                    }
                }
            }
            bucket => {
                let (src, expected) = match bucket {
                    0 => { let r = generate_rich_jit_case(&mut rng, case_seed); (r.source, Some(r.expected)) }
                    1 => { let n = generate_nested_agg_case(&mut rng, case_seed); (n.source, Some(n.expected)) }
                    _ => { let p = loop { let s = rng.next_u64(); let c = generate_ast_program(&mut rng, s, false); if !c.use_decimal { break c; } }; (render_ast_program(&p), eval_ast_program(&p).ok()) }
                };
                if let Some(exp) = expected && let Ok(m) = parse_module(&src) && check_module(&m).is_ok() {
                    match compile_module_object(&m) {
                        Ok(art) => match verify_aot_i64_binary(&art.object_bytes, exp, "aot_mode") {
                            Ok(()) => { telemetry.aot_binaries.fetch_add(1, Ordering::Relaxed); }
                            Err(e) => record_aot_error(&bugs, &e, case_seed, &src, |c| classify_aot_i64_failure(c, exp, "shrink_aot")),
                        },
                        Err(e) => {
                            let _ = bugs.record_classified_bug("aot", "aot_compile_fail", &format!("{e}"), case_seed, &src, |c| {
                                classify_aot_i64_failure(c, exp, "shrink_aot")
                            });
                        }
                    }
                }
            }
        }
        iter = iter.wrapping_add(1);
    }
}

pub fn run_emit_worker(
    seed: u64,
    telemetry: Arc<Telemetry>,
    bugs: Arc<BugRegistry>,
    stop: Arc<AtomicBool>,
) {
    let mut rng = Rng::new(seed);
    let mut iter = 0u64;
    while !stop.load(Ordering::Acquire) {
        run_emit_step(&mut rng, &telemetry, &bugs, iter.is_multiple_of(4));
        iter = iter.wrapping_add(1);
    }
}
