//! Verification tests for the recursive random Rich-SAL AST fuzzer and WGSL kernel generator.

use sal_burnin::diff::DiffConfig;
use sal_burnin::diff_ast::{run_ast_batch, verify_wgsl_ast_module};
use sal_burnin::diff_exec::AotRtCache;
use sal_burnin::gen_ast::{generate_ast_program, render_ast_program};
use sal_burnin::gen_ast_eval::eval_ast_program;
use sal_burnin::gen_wgsl_ast::{generate_wgsl_ast_case, generate_wgsl_illegal_ast};
use sal_burnin::rng::Rng;
use sal_burnin::shrink::BugRegistry;
use sal_burnin::telemetry::Telemetry;
use sal_codegen::runtime::sal_rt_live_allocations;
use sal_codegen::{EmitError, EmitTarget, emit_module};
use sal_core::{check_module, parse_module};
use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct CleanDir(PathBuf);

impl Drop for CleanDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn make_temp_out(tag: &str) -> CleanDir {
    let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!("sal_ast_fuzz_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).expect("create temp dir");
    CleanDir(p)
}

#[test]
fn ast_fuzzer_300_seeds_ref_jit_wasm_and_30_aot_emit() {
    let out = make_temp_out("rich");
    let telemetry = Arc::new(Telemetry::new(60, out.0.clone()).expect("telemetry"));
    let bugs = Arc::new(BugRegistry::new(out.0.clone(), Arc::clone(&telemetry)));
    let mut rt_cache = AotRtCache::new();
    let cfg = DiffConfig {
        run_aot: true,
        run_emit: true,
        check_global_leaks: true,
    };

    let mut unique_sources = BTreeSet::new();
    let mut dec_count = 0usize;
    let mut scalar_edit_count = 0usize;
    let mut trap_count = 0usize;
    let mut heavy_ok_count = 0usize;
    let mut cases = Vec::with_capacity(320);

    for idx in 0..320u64 {
        let seed = 0x5A1_A570_0000_0000u64.wrapping_add(idx);
        let mut rng = Rng::new(seed);
        let allow_traps = idx % 5 == 4;
        let prog = generate_ast_program(&mut rng, seed, allow_traps);
        let src = render_ast_program(&prog);
        unique_sources.insert(src);

        let eval_res = eval_ast_program(&prog);
        if eval_res.is_err() {
            trap_count += 1;
        }
        if prog.use_decimal {
            dec_count += 1;
        }
        if prog.has_scalar_edit {
            scalar_edit_count += 1;
        }

        let run_heavy = eval_res.is_ok() && heavy_ok_count < 36;
        if run_heavy {
            heavy_ok_count += 1;
        }
        cases.push((prog, run_heavy));
    }

    run_ast_batch(&cases, cfg, &mut rt_cache, &telemetry, &bugs);

    if bugs.bug_count() != 0 {
        let mut dump = String::new();
        if let Ok(entries) = fs::read_dir(out.0.join("bugs")) {
            let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            paths.sort();
            for p in paths {
                let rep = fs::read_to_string(p.join("report.txt")).unwrap_or_default();
                let detail_part = rep.split("--- Shrunk Repro ---").next().unwrap_or(&rep);
                dump.push_str(&format!("\n=== {} ===\n{detail_part}\n", p.display()));
            }
        }
        panic!("AST fuzzer found {} bug(s):{dump}", bugs.bug_count());
    }
    assert!(unique_sources.len() >= 300, "expected >= 300 distinct AST programs, got {}", unique_sources.len());
    assert!(dec_count >= 50, "expected >= 50 Decimal AST programs, got {dec_count}");
    assert!(scalar_edit_count >= 50, "expected >= 50 scalar-edit AST programs, got {scalar_edit_count}");
    assert!(trap_count >= 5, "expected >= 5 trapping AST programs, got {trap_count}");
    assert!(heavy_ok_count >= 30, "expected >= 30 AOT+emit runs, got {heavy_ok_count}");
    assert_eq!(sal_rt_live_allocations(), 0, "final live allocations must be 0");
}

#[test]
fn wgsl_ast_fuzzer_100_seeds_valid_and_illegal() {
    let mut unique_valid = BTreeSet::new();
    let mut illegal_labels = BTreeSet::new();

    for idx in 0..120u64 {
        let seed = 0x5A1_B651_0000_0000u64.wrapping_add(idx);
        let mut rng = Rng::new(seed);
        let valid = generate_wgsl_ast_case(&mut rng, seed);
        let m = parse_module(&valid.source)
            .unwrap_or_else(|e| panic!("valid WGSL seed {seed:#x} failed parse: {e}\n{}", valid.source));
        check_module(&m)
            .unwrap_or_else(|e| panic!("valid WGSL seed {seed:#x} failed check: {e}\n{}", valid.source));
        verify_wgsl_ast_module(&m, &valid.expected_fns)
            .unwrap_or_else(|(sig, d)| panic!("valid WGSL seed {seed:#x} failed ({sig}): {d}\n{}", valid.source));
        unique_valid.insert(valid.source);

        let illegal = generate_wgsl_illegal_ast(&mut rng, seed);
        let bm = parse_module(&illegal.source)
            .unwrap_or_else(|e| panic!("illegal WGSL {} failed parse: {e}\n{}", illegal.label, illegal.source));
        check_module(&bm)
            .unwrap_or_else(|e| panic!("illegal WGSL {} failed check: {e}\n{}", illegal.label, illegal.source));
        match emit_module(&bm, EmitTarget::Wgsl) {
            Err(EmitError::Unsupported { target: "wgsl", .. }) => {}
            Ok(out) => panic!("WGSL accepted illegal {} ({} bytes):\n{}", illegal.label, out.len(), illegal.source),
            Err(other) => panic!("WGSL wrong error on {}: {other}", illegal.label),
        }
        illegal_labels.insert(illegal.label);
    }

    assert!(unique_valid.len() >= 100, "expected >= 100 distinct valid WGSL kernels, got {}", unique_valid.len());
    assert!(illegal_labels.len() >= 6, "expected >= 6 distinct illegal WGSL categories, got {}", illegal_labels.len());
}
