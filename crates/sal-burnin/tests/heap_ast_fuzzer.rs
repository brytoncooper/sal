//! Randomized AST fuzzing tests for SAL heap runtime (`String`, `Bytes`, CoW `List`/`Map`,
//! generational `Pool`), valid `Secret<T>`/`must` programs, and adversarial negative soundness.

use sal_burnin::diff::DiffConfig;
use sal_burnin::diff_heap_ast::{verify_negative_secret_must_case, verify_valid_heap_ast_case};
use sal_burnin::gen_heap_ast::{
    HeapAstFamily, generate_heap_ast_case, generate_negative_secret_must_case,
};
use sal_burnin::rng::Rng;
use sal_burnin::shrink::BugRegistry;
use sal_burnin::telemetry::Telemetry;
use sal_codegen::runtime::{reset_runtime_state, sal_rt_live_allocations};
use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

static DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct CleanDir(PathBuf);

impl Drop for CleanDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn make_temp_out(tag: &str) -> CleanDir {
    let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!("sal_heap_ast_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).expect("create temp dir");
    CleanDir(p)
}

fn dump_bugs(out_dir: &std::path::Path) -> String {
    let mut dump = String::new();
    if let Ok(entries) = fs::read_dir(out_dir.join("bugs")) {
        let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        paths.sort();
        for p in paths {
            let rep = fs::read_to_string(p.join("report.txt")).unwrap_or_default();
            dump.push_str(&format!("\n=== {} ===\n{rep}\n", p.display()));
        }
    }
    dump
}

#[test]
fn heap_ast_fuzzer_240_valid_seeds_zero_divergences_and_zero_leaks() {
    reset_runtime_state();
    let out = make_temp_out("valid");
    let telemetry = Arc::new(Telemetry::new(60, out.0.clone()).expect("telemetry"));
    let bugs = Arc::new(BugRegistry::new(out.0.clone(), Arc::clone(&telemetry)));
    let cfg = DiffConfig {
        run_aot: false,
        run_emit: false,
        check_global_leaks: true,
    };

    let families = [
        HeapAstFamily::StringBytes,
        HeapAstFamily::CowListMap,
        HeapAstFamily::GenPool,
        HeapAstFamily::ValidSecretMust,
    ];
    let mut unique_sources = BTreeSet::new();
    let mut wasm_checked = 0usize;

    for idx in 0..240u64 {
        let seed = 0x5A1_BEA9_0000_0000u64.wrapping_add(idx);
        let mut rng = Rng::new(seed);
        let family = families[usize::try_from(idx % 4).expect("mod 4 fits usize")];
        let case = generate_heap_ast_case(&mut rng, seed, family);
        if case.wasm_supported {
            wasm_checked += 1;
        }
        unique_sources.insert(case.source.clone());
        let ok = verify_valid_heap_ast_case(&case, cfg, &telemetry, &bugs);
        assert!(
            ok,
            "valid heap AST seed {seed:#x} ({family:?}) failed:{}",
            dump_bugs(&out.0)
        );
        assert_eq!(
            sal_rt_live_allocations(),
            0,
            "leak detected after seed {seed:#x} ({family:?})"
        );
    }

    assert_eq!(
        bugs.bug_count(),
        0,
        "heap AST fuzzer recorded bugs:{}",
        dump_bugs(&out.0)
    );
    assert!(
        unique_sources.len() >= 220,
        "expected >= 220 structurally distinct valid programs, got {}",
        unique_sources.len()
    );
    assert!(
        wasm_checked >= 15,
        "expected >= 15 WASM-checked Secret<Int> programs, got {wasm_checked}"
    );
    assert_eq!(sal_rt_live_allocations(), 0, "final live allocations must be 0");
}

#[test]
fn heap_ast_fuzzer_120_negative_secret_and_must_seeds_100_percent_rejected() {
    let out = make_temp_out("negative");
    let telemetry = Arc::new(Telemetry::new(60, out.0.clone()).expect("telemetry"));
    let bugs = Arc::new(BugRegistry::new(out.0.clone(), Arc::clone(&telemetry)));

    let mut unique_sources = BTreeSet::new();
    let mut labels = BTreeSet::new();

    for idx in 0..120u64 {
        let seed = 0x5A1_BAD0_0000_0000u64.wrapping_add(idx);
        let mut rng = Rng::new(seed);
        let case = generate_negative_secret_must_case(&mut rng, seed);
        unique_sources.insert(case.source.clone());
        labels.insert(case.label);
        let rejected = verify_negative_secret_must_case(&case, &telemetry, &bugs);
        assert!(
            rejected,
            "negative seed {seed:#x} ({}) failed check:{}",
            case.label,
            dump_bugs(&out.0)
        );
    }

    assert_eq!(
        bugs.bug_count(),
        0,
        "negative soundness fuzzer recorded bugs:{}",
        dump_bugs(&out.0)
    );
    assert!(
        unique_sources.len() >= 100,
        "expected >= 100 distinct negative programs, got {}",
        unique_sources.len()
    );
    assert!(
        labels.len() >= 10,
        "expected >= 10 distinct negative Secret/must categories, got {} ({labels:?})",
        labels.len()
    );
}
