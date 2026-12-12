//! Differential fuzzer for `SAL-MIR -> LLVM -O3` against the `sal_interp` oracle and Cranelift JIT.
//!
//! Verifies bit-for-bit equality (values, IEEE-754 float bit patterns, traps, and zero runtime
//! leaks) across `sal_interp == Cranelift JIT == LLVM -O3` on seeded random Rich-SAL ASTs,
//! record/choice/edit programs, exact-width integer programs, and floating-point programs.

mod common;

use sal_burnin::gen_ast::{generate_ast_program, render_ast_program};
use sal_burnin::gen_ast_eval::eval_ast_program;
use sal_burnin::gen_numeric::{generate_float_case, generate_width_case};
use sal_burnin::gen_rich::generate_rich_jit_case;
use sal_burnin::rng::Rng;
use sal_burnin::sal_interp::{EvalOutcome, EvalValue, eval_checked_module};
use sal_codegen::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_codegen::llvm::find_clang;
use sal_codegen::runtime::{sal_rt_dec_mark, sal_rt_live_allocations};
use sal_codegen::{
    JitError, LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native,
};
use sal_core::Module;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Outcome {
    Int(i64),
    FloatBits(u64),
    Trap,
}

struct RtLib {
    _dir: common::TempDir,
    archive: PathBuf,
    flags: Vec<String>,
}

impl RtLib {
    fn build(tag: &str) -> Self {
        let dir = common::make_temp_dir(tag);
        let archive = dir.0.join("libsal_rt.a");
        let flags = build_runtime_staticlib(&archive).expect("build libsal_rt.a");
        Self { _dir: dir, archive, flags }
    }
}

fn eval_interp_i64(module: &Module, entry: &str) -> Outcome {
    match eval_checked_module(module, entry, 200_000).expect("sal_interp run") {
        EvalOutcome::Value(EvalValue::Int(v)) => Outcome::Int(v),
        EvalOutcome::Fault(_) => Outcome::Trap,
        other => panic!("unexpected sal_interp i64 outcome: {other:?}"),
    }
}

fn eval_interp_f64(module: &Module, entry: &str) -> Outcome {
    match eval_checked_module(module, entry, 200_000).expect("sal_interp float run") {
        EvalOutcome::Value(EvalValue::Float64(v)) => Outcome::FloatBits(v.to_bits()),
        EvalOutcome::Fault(_) => Outcome::Trap,
        other => panic!("unexpected sal_interp f64 outcome: {other:?}"),
    }
}

fn eval_jit_i64(module: &Module, entry: &str) -> Outcome {
    static JIT_LOCK: Mutex<()> = Mutex::new(());
    let _guard = JIT_LOCK.lock().expect("lock jit");
    let jit = compile_module_native(module).expect("Cranelift JIT compile");
    let mark = sal_rt_dec_mark();
    let out = match jit.call_i64(entry, &[]) {
        Ok(v) => Outcome::Int(v),
        Err(JitError::RuntimeTrap { .. }) => Outcome::Trap,
        Err(e) => panic!("Cranelift JIT error on `{entry}`: {e}"),
    };
    assert_eq!(sal_rt_dec_mark(), mark, "Cranelift JIT leaked decimal handles");
    assert_eq!(sal_rt_live_allocations(), 0, "Cranelift JIT leaked live allocations");
    out
}

fn eval_jit_f64(module: &Module, entry: &str) -> Outcome {
    let jit = compile_module_native(module).expect("Cranelift JIT float compile");
    match jit.call_f64(entry, &[]) {
        Ok(v) => Outcome::FloatBits(v.to_bits()),
        Err(JitError::RuntimeTrap { .. }) => Outcome::Trap,
        Err(e) => panic!("Cranelift JIT float error on `{entry}`: {e}"),
    }
}

fn run_llvm_i64(module: &Module, entry: &str, rt: &RtLib, dir: &Path, idx: usize) -> Outcome {
    let art = compile_module_llvm_object(
        module,
        &LlvmBuildOptions { opt: LlvmOptLevel::O3, entries: None, ..LlvmBuildOptions::default() },
    )
    .unwrap_or_else(|e| panic!("LLVM -O3 compile failed on case {idx}: {e}"));
    let needs_rt = art.needs_sal_runtime();
    let obj = dir.join(format!("c{idx}.o"));
    let exe = dir.join(format!("c{idx}"));
    fs::write(&obj, &art.object_bytes).expect("write llvm object");
    let c_main = if needs_rt {
        format!(
            "#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
             static void on_trap(int sig) {{ _Exit(128 + sig); }}\n\
             extern int64_t {entry}(void);\nextern int64_t sal_rt_live_allocations(void);\n\
             int main(void) {{\n\
             \x20 signal(SIGILL, on_trap); signal(SIGABRT, on_trap); signal(SIGFPE, on_trap);\n\
             #ifdef SIGTRAP\n  signal(SIGTRAP, on_trap);\n#endif\n\
             \x20 int64_t r = {entry}();\n\
             \x20 printf(\"%lld %lld\\n\", (long long)r, (long long)sal_rt_live_allocations());\n\
             \x20 return 0;\n}}\n"
        )
    } else {
        format!(
            "#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
             static void on_trap(int sig) {{ _Exit(128 + sig); }}\n\
             extern int64_t {entry}(void);\n\
             int main(void) {{\n\
             \x20 signal(SIGILL, on_trap); signal(SIGABRT, on_trap); signal(SIGFPE, on_trap);\n\
             #ifdef SIGTRAP\n  signal(SIGTRAP, on_trap);\n#endif\n\
             \x20 printf(\"%lld 0\\n\", (long long){entry}());\n  return 0;\n}}\n"
        )
    };
    let libs: &[&Path] = if needs_rt { &[rt.archive.as_path()] } else { &[] };
    let flags: &[String] = if needs_rt { &rt.flags } else { &[] };
    link_c_harness_with_libs(&obj, libs, flags, &c_main, &exe)
        .unwrap_or_else(|e| panic!("LLVM -O3 link failed on case {idx}: {e}"));
    let out = Command::new(&exe).output().expect("execute LLVM -O3 binary");
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        let nums: Vec<i64> = text.split_whitespace().map(|s| s.parse().expect("parse i64")).collect();
        assert_eq!(nums.len(), 2, "malformed LLVM stdout `{text}`");
        assert_eq!(nums[1], 0, "LLVM -O3 binary leaked {} runtime allocations", nums[1]);
        return Outcome::Int(nums[0]);
    }
    match out.status.code() {
        Some(c) if c >= 128 => Outcome::Trap,
        other => panic!(
            "LLVM -O3 case {idx} unexpected exit {other:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        ),
    }
}

fn run_llvm_f64(module: &Module, entry: &str, dir: &Path, idx: usize) -> Outcome {
    let art = compile_module_llvm_object(
        module,
        &LlvmBuildOptions { opt: LlvmOptLevel::O3, entries: None, ..LlvmBuildOptions::default() },
    )
    .unwrap_or_else(|e| panic!("LLVM -O3 float compile failed on case {idx}: {e}"));
    let obj = dir.join(format!("f{idx}.o"));
    let exe = dir.join(format!("f{idx}"));
    fs::write(&obj, &art.object_bytes).expect("write llvm float object");
    let c_main = format!(
        "#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
         #include <string.h>\nstatic void on_trap(int sig) {{ _Exit(128 + sig); }}\n\
         extern double {entry}(void);\nint main(void) {{\n\
         \x20 signal(SIGILL, on_trap); signal(SIGABRT, on_trap); signal(SIGFPE, on_trap);\n\
         #ifdef SIGTRAP\n  signal(SIGTRAP, on_trap);\n#endif\n\
         \x20 double v = {entry}(); uint64_t bits = 0; memcpy(&bits, &v, sizeof(bits));\n\
         \x20 printf(\"%llu\\n\", (unsigned long long)bits); return 0;\n}}\n"
    );
    link_c_harness_with_libs(&obj, &[], &[], &c_main, &exe)
        .unwrap_or_else(|e| panic!("LLVM -O3 float link failed on case {idx}: {e}"));
    let out = Command::new(&exe).output().expect("execute LLVM -O3 float binary");
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        return Outcome::FloatBits(text.trim().parse().expect("parse f64 bits"));
    }
    match out.status.code() {
        Some(c) if c >= 128 => Outcome::Trap,
        other => panic!("LLVM -O3 float case {idx} unexpected exit {other:?}"),
    }
}

struct FuzzCase {
    label: String,
    seed: u64,
    src: String,
    module: Module,
    entry: &'static str,
    is_float: bool,
    expected: Outcome,
}

fn verify_llvm_parallel(cases: &[FuzzCase], rt: &RtLib, dir: &Path) {
    let failures: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let chunk_size = cases.len().div_ceil(4).max(1);
    std::thread::scope(|s| {
        for (chunk_idx, chunk) in cases.chunks(chunk_size).enumerate() {
            let base = chunk_idx * chunk_size;
            let failures = &failures;
            s.spawn(move || {
                for (off, case) in chunk.iter().enumerate() {
                    let idx = base + off;
                    let got = if case.is_float {
                        run_llvm_f64(&case.module, case.entry, dir, idx)
                    } else {
                        run_llvm_i64(&case.module, case.entry, rt, dir, idx)
                    };
                    if got != case.expected {
                        failures.lock().expect("lock failures").push(format!(
                            "[{} seed={:#x}] expected {:?} (sal_interp == Cranelift JIT), got LLVM -O3 {:?}\n{}",
                            case.label, case.seed, case.expected, got, case.src
                        ));
                    }
                }
            });
        }
    });
    let errs = failures.into_inner().expect("unwrap failures");
    assert!(errs.is_empty(), "LLVM -O3 differential fuzzer found {} mismatch(es):\n{}", errs.len(), errs.join("\n---\n"));
}

#[test]
fn llvm_o3_differential_ast_fuzzer_32_seeds() {
    let mut unique_sources = BTreeSet::new();
    let mut dec_count = 0usize;
    let mut scalar_edit_count = 0usize;
    let mut trap_count = 0usize;
    let mut cases = Vec::with_capacity(32);

    for idx in 0..32u64 {
        let seed = 0x5A1_11F0_0000_0000u64.wrapping_add(idx);
        let mut rng = Rng::new(seed);
        let allow_traps = idx % 3 == 2;
        let prog = generate_ast_program(&mut rng, seed, allow_traps);
        let src = render_ast_program(&prog);
        unique_sources.insert(src.clone());
        if prog.use_decimal {
            dec_count += 1;
        }
        if prog.has_scalar_edit {
            scalar_edit_count += 1;
        }
        let ref_out = match eval_ast_program(&prog) {
            Ok(v) => Outcome::Int(v),
            Err(_) => {
                trap_count += 1;
                Outcome::Trap
            }
        };
        let module = common::check_sal(&src);
        let interp_out = eval_interp_i64(&module, "entry");
        let jit_out = eval_jit_i64(&module, "entry");
        assert_eq!(interp_out, ref_out, "AST seed {seed:#x}: sal_interp != eval_ast_program\n{src}");
        assert_eq!(jit_out, interp_out, "AST seed {seed:#x}: Cranelift JIT != sal_interp\n{src}");
        cases.push(FuzzCase {
            label: format!("ast_{idx}"),
            seed,
            src,
            module,
            entry: "entry",
            is_float: false,
            expected: interp_out,
        });
    }

    assert!(unique_sources.len() >= 32, "expected >= 32 distinct AST programs");
    assert!(dec_count >= 5, "expected >= 5 Decimal AST seeds, got {dec_count}");
    assert!(scalar_edit_count >= 5, "expected >= 5 scalar-edit AST seeds, got {scalar_edit_count}");
    assert!(trap_count >= 3, "expected >= 3 trapping AST seeds, got {trap_count}");

    if find_clang().is_none() {
        eprintln!("skipping LLVM -O3 execution in llvm_fuzzer: no clang found");
        return;
    }
    let rt = RtLib::build("llvm_fuzz_ast_rt");
    let work = common::make_temp_dir("llvm_fuzz_ast_bin");
    verify_llvm_parallel(&cases, &rt, &work.0);
}

#[test]
fn llvm_o3_differential_rich_width_and_float_fuzzer() {
    let mut cases = Vec::with_capacity(28);
    let mut width_traps = 0usize;

    for idx in 0..8u64 {
        let seed = 0x5A1_11F1_0000_0000u64.wrapping_add(idx);
        let mut rng = Rng::new(seed);
        let rc = generate_rich_jit_case(&mut rng, seed);
        let module = common::check_sal(&rc.source);
        let interp = eval_interp_i64(&module, "entry");
        let jit = eval_jit_i64(&module, "entry");
        assert_eq!(interp, Outcome::Int(rc.expected), "rich seed {seed:#x}: interp mismatch");
        assert_eq!(jit, interp, "rich seed {seed:#x}: JIT mismatch");
        cases.push(FuzzCase {
            label: format!("rich_{idx}"),
            seed,
            src: rc.source,
            module,
            entry: "entry",
            is_float: false,
            expected: interp,
        });
    }

    for idx in 0..12u64 {
        let seed = 0x5A1_11F2_0000_0000u64.wrapping_add(idx);
        let mut rng = Rng::new(seed);
        let wc = generate_width_case(&mut rng, seed);
        let module = common::check_sal(&wc.source);
        let interp = eval_interp_i64(&module, "entry");
        let jit = eval_jit_i64(&module, "entry");
        let ref_out = wc.expected.map_or(Outcome::Trap, Outcome::Int);
        if ref_out == Outcome::Trap {
            width_traps += 1;
        }
        assert_eq!(interp, ref_out, "width seed {seed:#x}: interp mismatch\n{}", wc.source);
        assert_eq!(jit, interp, "width seed {seed:#x}: JIT mismatch\n{}", wc.source);
        cases.push(FuzzCase {
            label: format!("width_{idx}"),
            seed,
            src: wc.source,
            module,
            entry: "entry",
            is_float: false,
            expected: interp,
        });
    }

    for idx in 0..8u64 {
        let seed = 0x5A1_11F3_0000_0000u64.wrapping_add(idx);
        let mut rng = Rng::new(seed);
        let fc = generate_float_case(&mut rng, seed);
        let module = common::check_sal(&fc.source);
        let interp = eval_interp_f64(&module, "entryFloat");
        let jit = eval_jit_f64(&module, "entryFloat");
        assert_eq!(interp, Outcome::FloatBits(fc.expected_bits), "float seed {seed:#x}: interp mismatch");
        assert_eq!(jit, interp, "float seed {seed:#x}: JIT mismatch");
        cases.push(FuzzCase {
            label: format!("float_{idx}"),
            seed,
            src: fc.source,
            module,
            entry: "entryFloat",
            is_float: true,
            expected: interp,
        });
    }

    assert!(width_traps >= 1, "expected >= 1 trapping width seed");
    if find_clang().is_none() {
        eprintln!("skipping LLVM -O3 rich/numeric execution: no clang found");
        return;
    }
    let rt = RtLib::build("llvm_fuzz_num_rt");
    let work = common::make_temp_dir("llvm_fuzz_num_bin");
    verify_llvm_parallel(&cases, &rt, &work.0);
}
