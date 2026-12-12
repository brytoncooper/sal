//! Sound range-based trap elision in the LLVM IR backend.
//!
//! * A `for` loop with a bounded accumulator gets a guarded fast copy (`nsw` adds) next to the
//!   original checked copy, and huge runtime bounds (`Int::MAX`) still trap through the latter.
//! * `edit`-escaped locals, recursive return ranges, and `Div` / `Rem` guards stay sound.
//! * The `Zero` store of a `$br` branch temporary is skipped only when every path writes it.
//!
//! Every case runs natively (LLVM `-O3` / `-Oz`) and is pinned against the Cranelift JIT.

mod common;

use common::{TempDir, check_sal, lock_and_reset};
use sal_mir::mir::{MirExprKind, MirModule, MirStmt, MirType, lower_module_to_mir};
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_native::llvm::{emit_mir_llvm_ir, find_clang};
use sal_native::{JitError, LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, emit_module_llvm_ir};
use std::fmt::Write as _;
use std::fs;
use std::process::Command;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RangeOutcome {
    V(i64),
    Trap,
}

type RangeCase = (&'static str, &'static [i64], RangeOutcome);

fn range_c_harness(cases: &[RangeCase]) -> String {
    let mut decls = std::collections::BTreeMap::new();
    let mut body = String::new();
    for (idx, (name, args, _)) in cases.iter().enumerate() {
        decls.insert(*name, vec!["int64_t"; args.len()].join(", "));
        let call: Vec<String> = args.iter().map(|a| if *a == i64::MIN { "INT64_MIN".to_string() } else { format!("{a}LL") }).collect();
        let _ = writeln!(body, "    case {idx}: r = {name}({}); break;", call.join(", "));
    }
    let mut out = String::from(
        "#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
         static void on_trap(int sig) { _Exit(128 + sig); }\n",
    );
    for (name, params) in decls {
        let params = if params.is_empty() { "void".to_string() } else { params };
        let _ = writeln!(out, "extern int64_t {name}({params});");
    }
    let _ = write!(
        out,
        "int main(int argc, char **argv) {{\n  signal(SIGILL, on_trap); signal(SIGABRT, on_trap);\n\
         \x20 signal(SIGFPE, on_trap);\n#ifdef SIGTRAP\n  signal(SIGTRAP, on_trap);\n#endif\n\
         \x20 int64_t r = 0;\n  switch (argc > 1 ? atoi(argv[1]) : -1) {{\n{body}    default: return 99;\n  }}\n\
         \x20 printf(\"%lld\\n\", (long long)r);\n  return 0;\n}}\n"
    );
    out
}

fn range_run_native(exe: &std::path::Path, idx: usize) -> RangeOutcome {
    let out = Command::new(exe).arg(idx.to_string()).output().expect("run native case");
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        return RangeOutcome::V(text.trim().parse().unwrap_or_else(|_| panic!("bad output `{text}`")));
    }
    match out.status.code() {
        Some(c) if c >= 128 => RangeOutcome::Trap,
        other => panic!("{} case {idx} crashed ({other:?}): {}", exe.display(), String::from_utf8_lossy(&out.stderr)),
    }
}

/// Check every case on the Cranelift JIT, then on native LLVM `-O3` / `-Oz` builds.
fn range_check_cases(label: &str, src: &str, cases: &[RangeCase]) {
    let module = check_sal(src);
    let jit = compile_module_native(&module).expect("Cranelift JIT");
    for (name, args, expected) in cases {
        let _guard = lock_and_reset();
        let got = match jit.call_i64(name, args) {
            Ok(v) => RangeOutcome::V(v),
            Err(JitError::RuntimeTrap { .. }) => RangeOutcome::Trap,
            Err(e) => panic!("{label}/{name}({args:?}) JIT error: {e}"),
        };
        assert_eq!(&got, expected, "{label}/{name}({args:?}): JIT");
    }
    if find_clang().is_none() {
        eprintln!("skipping `{label}` LLVM execution: no clang found");
        return;
    }
    let dir = TempDir::new(label);
    let c_main = range_c_harness(cases);
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() })
            .unwrap_or_else(|e| panic!("{label}: LLVM {opt:?}: {e}"));
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        fs::write(&obj, &art.object_bytes).expect("write object");
        let archive = dir.path().join("libsal_rt.a");
        let (libs, flags) = if art.needs_sal_runtime() {
            (vec![archive.as_path()], build_runtime_staticlib(&archive).expect("build libsal_rt.a"))
        } else {
            (Vec::new(), Vec::new())
        };
        link_c_harness_with_libs(&obj, &libs, &flags, &c_main, &exe).unwrap_or_else(|e| panic!("link {label}/{opt:?}: {e}"));
        for (idx, (name, args, expected)) in cases.iter().enumerate() {
            assert_eq!(range_run_native(&exe, idx), *expected, "{label}: {opt:?} {name}{args:?}");
        }
    }
}

/// The IR text of `define ... @"name"(...) { ... }`.
fn range_fn_ir<'a>(ir: &'a str, name: &str) -> &'a str {
    let head = format!("@\"{name}\"(");
    let start = ir
        .lines()
        .scan(0usize, |pos, line| {
            let at = *pos;
            *pos += line.len() + 1;
            Some((at, line))
        })
        .find(|(_, line)| line.starts_with("define ") && line.contains(&head))
        .map(|(at, _)| at)
        .unwrap_or_else(|| panic!("no definition of `{name}` in:\n{ir}"));
    let len = ir[start..].find("\n}\n").map_or(ir.len() - start, |end| end + 3);
    &ir[start..start + len]
}

/// The fast loop copy of a versioned `for`: from its `forfast` block to the `forchecked` block.
fn range_fast_copy(f: &str) -> &str {
    let start = f.find("\nforfast").unwrap_or_else(|| panic!("no fast copy:\n{f}"));
    let end = f.find("\nforchecked").unwrap_or_else(|| panic!("no checked copy:\n{f}"));
    &f[start..end]
}

const LOOP_RANGE_SAL: &str = "\
function bigSteps(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + 1000000000000000000\n  end\n  return acc\nend\n\
function mixSum(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + (i % 10) - 3\n  end\n  return acc\nend\n\
function branchSum(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + if i % 2 == 0\n      3\n    else\n      -5\n    end\n  end\n  return acc\nend\n\
function divSafe(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + 100 / (i % 5 + 1)\n  end\n  return acc\nend\n\
function bump(edit v: Int) returns Unit\n  v = v + 4611686018427387904\nend\n\
function escaped(k: Int) returns Int\n  var x = 1\n  bump(edit x)\n  return x * k\nend\n\
function rec(n: Int) returns Int\n  if n <= 0\n    return 1\n  end\n  return rec(n - 1) * 2\nend\n";

#[test]
fn bounded_accumulators_get_guarded_fast_loops_and_huge_bounds_still_trap() {
    let ir = emit_module_llvm_ir(&check_sal(LOOP_RANGE_SAL), None).expect("emit LOOP_RANGE_SAL");
    let big = range_fn_ir(&ir, "bigSteps");
    assert!(big.contains("forfast") && big.contains("forchecked"), "bigSteps must be versioned:\n{big}");
    let guard = big.lines().find(|l| l.contains("icmp sle i64")).unwrap_or_else(|| panic!("no guard:\n{big}"));
    assert!(guard.ends_with(", 8"), "1e18 steps from 0 are safe for at most 8 iterations: `{guard}`\n{big}");
    assert!(range_fast_copy(big).contains("add nsw i64 %"), "fast copy must add without a trap:\n{big}");
    assert!(big.contains("@\"llvm.sadd.with.overflow.i64\""), "checked copy must keep the overflow trap:\n{big}");
    for name in ["bigSteps", "mixSum", "branchSum", "divSafe"] {
        let fast = range_fast_copy(range_fn_ir(&ir, name));
        assert!(!fast.contains("trap_label") && !fast.contains("with.overflow"), "{name} fast copy must be trap-free:\n{fast}");
    }
    let div = range_fn_ir(&ir, "divSafe");
    assert!(!div.contains("@.sal.trap(i32 2)"), "divisor in 1..=5 never traps:\n{div}");
    assert!(
        range_fn_ir(&ir, "escaped").contains("@\"llvm.smul.with.overflow.i64\""),
        "an `edit`-escaped local must not keep its pre-call range"
    );
    assert!(range_fn_ir(&ir, "rec").contains("@\"llvm.smul.with.overflow.i64\""), "recursive range must stay unknown");
    let cases: &[RangeCase] = &[
        ("bigSteps", &[8], RangeOutcome::V(8_000_000_000_000_000_000)),
        ("bigSteps", &[9], RangeOutcome::V(9_000_000_000_000_000_000)),
        ("bigSteps", &[10], RangeOutcome::Trap),
        ("bigSteps", &[i64::MAX], RangeOutcome::Trap),
        ("bigSteps", &[0], RangeOutcome::V(0)),
        ("bigSteps", &[-7], RangeOutcome::V(0)),
        ("mixSum", &[1000], RangeOutcome::V(1500)),
        ("mixSum", &[7], RangeOutcome::V(0)),
        ("branchSum", &[10], RangeOutcome::V(-10)),
        ("branchSum", &[1001], RangeOutcome::V(-997)),
        ("divSafe", &[5], RangeOutcome::V(228)),
        ("divSafe", &[10], RangeOutcome::V(456)),
        ("escaped", &[1], RangeOutcome::V(4_611_686_018_427_387_905)),
        ("escaped", &[2], RangeOutcome::Trap),
        ("escaped", &[-2], RangeOutcome::Trap),
        ("rec", &[10], RangeOutcome::V(1024)),
        ("rec", &[62], RangeOutcome::V(4_611_686_018_427_387_904)),
        ("rec", &[63], RangeOutcome::Trap),
    ];
    range_check_cases("range_loops", LOOP_RANGE_SAL, cases);
}

const BR_ZERO_SAL: &str = "\
choice Light\n  Red\n  Amber\n  Green(seconds: Int)\nend\n\
function pick(k: Int, s: Int) returns Int\n  let light = if k == 0\n    Red\n  else if k == 1\n    Amber\n  else\n    Green(seconds: s)\n  end\n\
  return match light\n    case Red\n      30\n    case Amber\n      5\n    case Green(seconds)\n      seconds * 2 + 1\n  end\nend\n\
function early(x: Int) returns Int\n  let y = if x > 0\n    x\n  else\n    return 100\n  end\n  return y + 1\nend\n";

/// Drop the `$br = ...` write from the `then` arm that follows the first aggregate `$br` temporary.
fn range_unassign_then_arm(mir: &mut MirModule, func: &str) -> bool {
    let Some(f) = mir.functions.iter_mut().find(|f| f.name == func) else { return false };
    let Some(idx) = f.body.iter().position(|s| {
        matches!(s, MirStmt::Let { name, ty: MirType::Choice(_), value } if name.starts_with("$br") && value.kind == MirExprKind::Zero)
    }) else {
        return false;
    };
    let MirStmt::Let { name, .. } = &f.body[idx] else { return false };
    let name = name.clone();
    let Some(MirStmt::If { then_body, .. }) = f.body.get_mut(idx + 1) else { return false };
    let before = then_body.len();
    then_body.retain(|s| !matches!(s, MirStmt::Assign { place, .. } if place.local == name));
    then_body.len() < before
}

#[test]
fn br_zero_store_is_skipped_only_when_every_path_writes_it() {
    let module = check_sal(BR_ZERO_SAL);
    let ir = emit_module_llvm_ir(&module, None).expect("emit BR_ZERO_SAL");
    let pick = range_fn_ir(&ir, "pick");
    assert!(!pick.contains("llvm.memset"), "definitely-assigned `$br` must not be zeroed:\n{pick}");
    let mut mir = lower_module_to_mir(&module, None).expect("lower BR_ZERO_SAL");
    assert!(range_unassign_then_arm(&mut mir, "pick"), "expected `let $br = Zero; if ...` in `pick`");
    let broken = emit_mir_llvm_ir(&mir, LlvmOptLevel::O3).expect("emit mutated MIR");
    assert!(
        range_fn_ir(&broken, "pick").contains("llvm.memset"),
        "a path that skips the write must keep the zeroing store:\n{broken}"
    );
    let cases: &[RangeCase] = &[
        ("pick", &[0, 9], RangeOutcome::V(30)),
        ("pick", &[1, 9], RangeOutcome::V(5)),
        ("pick", &[2, 20], RangeOutcome::V(41)),
        ("pick", &[2, i64::MAX], RangeOutcome::Trap),
        ("early", &[5], RangeOutcome::V(6)),
        ("early", &[-5], RangeOutcome::V(100)),
        ("early", &[i64::MAX], RangeOutcome::Trap),
    ];
    range_check_cases("range_br_zero", BR_ZERO_SAL, cases);
}

const REFINE_SAL: &str = "\
function holds(mask: UInt16, bit: UInt16) returns Bool\n  return bit < 16 and ((mask >> bit) & 1) == 1\nend\n\
function guarded(mask: UInt64, slot: UInt32) returns Int\n  if slot >= 64\n    return -1\n  else\n    return ((mask >> (slot as UInt64)) & 255) as Int\n  end\nend\n\
function eitherSide(x: Int, k: Int) returns Int\n  if k < 0 or k > 62\n    return 0\n  end\n  return x << k\nend\n\
function unguarded(mask: UInt16, bit: UInt16) returns Int\n  return (mask >> bit) as Int\nend\n\
function wrongSide(mask: UInt16, bit: UInt16) returns Int\n  if bit < 16\n    return 0\n  end\n  return (mask >> bit) as Int\nend\n\
function holdsI(mask: Int, bit: Int) returns Int\n  return if holds(mask as UInt16, bit as UInt16)\n    1\n  else\n    0\n  end\nend\n\
function guardedI(mask: Int, slot: Int) returns Int\n  return guarded(mask as UInt64, slot as UInt32)\nend\n\
function unguardedI(mask: Int, bit: Int) returns Int\n  return unguarded(mask as UInt16, bit as UInt16)\nend\n\
function wrongSideI(mask: Int, bit: Int) returns Int\n  return wrongSide(mask as UInt16, bit as UInt16)\nend\n";

#[test]
fn branch_conditions_refine_ranges_and_unguarded_shifts_still_trap() {
    let ir = emit_module_llvm_ir(&check_sal(REFINE_SAL), None).expect("emit REFINE_SAL");
    for name in ["holds", "guarded", "eitherSide"] {
        let f = range_fn_ir(&ir, name);
        assert!(!f.contains("trap_label"), "{name}: the guard proves the shift count:\n{f}");
    }
    for name in ["unguarded", "wrongSide"] {
        let f = range_fn_ir(&ir, name);
        assert!(f.contains("icmp uge i16") && f.contains("trap_label"), "{name} must keep its shift-count trap:\n{f}");
    }
    let cases: &[RangeCase] = &[
        ("holdsI", &[8, 3], RangeOutcome::V(1)),
        ("holdsI", &[8, 2], RangeOutcome::V(0)),
        ("holdsI", &[65_535, 16], RangeOutcome::V(0)),
        ("holdsI", &[65_535, 65_535], RangeOutcome::V(0)),
        ("guardedI", &[0x0f00, 8], RangeOutcome::V(15)),
        ("guardedI", &[i64::MAX, 62], RangeOutcome::V(1)),
        ("guardedI", &[i64::MAX, 63], RangeOutcome::V(0)),
        ("guardedI", &[0, 64], RangeOutcome::V(-1)),
        ("eitherSide", &[5, 3], RangeOutcome::V(40)),
        ("eitherSide", &[1, 62], RangeOutcome::V(1 << 62)),
        ("eitherSide", &[5, 63], RangeOutcome::V(0)),
        ("eitherSide", &[5, -1], RangeOutcome::V(0)),
        ("unguardedI", &[12, 2], RangeOutcome::V(3)),
        ("unguardedI", &[12, 16], RangeOutcome::Trap),
        ("wrongSideI", &[12, 2], RangeOutcome::V(0)),
        ("wrongSideI", &[12, 16], RangeOutcome::Trap),
    ];
    range_check_cases("range_refine", REFINE_SAL, cases);
}

const VIEW_LOOP_SAL: &str = "\
function total(s: Slice<Int>) returns Int\n  var acc = 0\n  for i in 0..sliceLength(s)\n    acc = acc + sliceGet(s, i)\n  end\n  return acc\nend\n\
function shifted(s: Slice<Int>) returns Int\n  var acc = 0\n  for i in 0..sliceLength(s)\n    acc = acc + sliceGet(s, i + 1)\n  end\n  return acc\nend\n\
function fromMinus(s: Slice<Int>, k: Int) returns Int\n  var acc = 0\n  for i in k..sliceLength(s)\n    acc = acc + sliceGet(s, i)\n  end\n  return acc\nend\n\
function totalDemo(k: Int) returns Int\n  let xs = [1, 2, 3, k]\n  return total(asSlice(xs))\nend\n\
function shiftedDemo(k: Int) returns Int\n  let xs = [1, 2, 3, k]\n  return shifted(asSlice(xs))\nend\n\
function fromMinusDemo(k: Int) returns Int\n  let xs = [1, 2, 3, 4]\n  return fromMinus(asSlice(xs), k)\nend\n";

#[test]
fn slice_length_loops_elide_only_proved_slice_bounds_checks() {
    let ir = emit_module_llvm_ir(&check_sal(VIEW_LOOP_SAL), None).expect("emit VIEW_LOOP_SAL");
    let total = range_fn_ir(&ir, "total");
    assert!(!total.contains("icmp uge"), "`for i in 0..sliceLength(s)` proves `sliceGet(s, i)`:\n{total}");
    for name in ["shifted", "fromMinus"] {
        let f = range_fn_ir(&ir, name);
        assert!(f.contains("icmp uge i64"), "{name} must keep its slice bounds trap:\n{f}");
    }
    let cases: &[RangeCase] = &[
        ("totalDemo", &[4], RangeOutcome::V(10)),
        ("totalDemo", &[i64::MAX], RangeOutcome::Trap),
        ("shiftedDemo", &[4], RangeOutcome::Trap),
        ("fromMinusDemo", &[0], RangeOutcome::V(10)),
        ("fromMinusDemo", &[2], RangeOutcome::V(7)),
        ("fromMinusDemo", &[-1], RangeOutcome::Trap),
    ];
    range_check_cases("range_view_loop", VIEW_LOOP_SAL, cases);
}

const ONCE_SAL: &str = "\
function once(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + i\n  end\n  return acc\nend\n\
function flat(x: Int) returns Int\n  return x * 3\nend\n\
function twice(n: Int) returns Int\n  var acc = 0\n  while acc < n\n    acc = acc + 2\n  end\n  return acc\nend\n\
function four(n: Int) returns Int\n  var acc = 1\n  while acc < n\n    acc = acc * 2\n  end\n  return acc\nend\n\
function shared(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + i * i\n  end\n  return acc\nend\n\
function down(n: Int) returns Int\n  for i in 0..n\n    if i == 3\n      return root(n - 1)\n    end\n  end\n  return 0\nend\n\
function root(x: Int) returns Int\n  return once(x) + flat(x) + twice(x) + twice(x + 1) + down(x) + shared(x) + four(x) + four(x + 1)\nend\n\
function other(x: Int) returns Int\n  return shared(x + 2) + four(x) + four(x + 3)\nend\n";

#[test]
fn few_call_site_loop_helpers_are_always_inlined_at_o3() {
    let module = check_sal(ONCE_SAL);
    let entries = Some(&["root", "other"][..]);
    let ir = emit_module_llvm_ir(&module, entries).expect("emit ONCE_SAL");
    let head = |name: &str| range_fn_ir(&ir, name).lines().next().unwrap_or_default().to_string();
    // One site, two sites in one caller, and one site in each of two exports (the
    // multi-export cliff) are all force-inlined.
    for name in ["once", "twice", "shared"] {
        assert!(head(name).contains("internal") && head(name).contains("alwaysinline"), "{name}:\n{ir}");
    }
    for name in ["flat", "four", "down", "root", "other"] {
        assert!(!head(name).contains("alwaysinline"), "{name}: loop-free, four call sites, recursion, or an entry:\n{ir}");
    }
    let mir = lower_module_to_mir(&module, entries).expect("lower ONCE_SAL");
    let oz = sal_native::llvm::emit_mir_llvm_ir_for_entries(&mir, LlvmOptLevel::Oz, entries).expect("emit -Oz");
    let oz_head = |name: &str| range_fn_ir(&oz, name).lines().next().unwrap_or_default().to_string();
    // `--size` force-inlines only tiny loop-free helpers, whose call sequence (by-pointer
    // aggregates, a call, a reload) outweighs their body; loops stay out of line.
    assert!(oz_head("flat").contains("alwaysinline"), "tiny accessor inlined at -Oz:\n{oz}");
    for name in ["once", "twice", "shared", "four", "down", "root", "other"] {
        assert!(!oz_head(name).contains("alwaysinline"), "{name}: a loop, recursion, or an entry at -Oz:\n{oz}");
    }
    assert!(!emit_module_llvm_ir(&module, None).expect("emit").contains("alwaysinline"), "exported helpers stay callable");
}

const MASK_SAL: &str = "\
function table() returns Array<Int, 32>\n  var t = [0; 32]\n  for i in 0..32\n    arraySet(edit t, i, i * 3)\n  end\n  return t\nend\n\
function maskGet(x: Int) returns Int\n  return arrayGet(table(), x & 31)\nend\n\
function orGet(x: Int) returns Int\n  return arrayGet(table(), (x & 15) | 16)\nend\n\
function xorGet(x: Int) returns Int\n  return arrayGet(table(), (x & 15) ^ ((x >> 4) & 16))\nend\n\
function shrGet(x: Int) returns Int\n  return arrayGet(table(), (x & 0x7FFFFFFFFFFFFFFF) >> 58)\nend\n\
function signedShr(x: Int) returns Int\n  return arrayGet(table(), (x >> 59) + 16)\nend\n\
function remMasked(x: Int) returns Int\n  return arrayGet(table(), (x & 1023) % 32)\nend\n\
function remAny(x: Int) returns Int\n  return arrayGet(table(), x % 32)\nend\n\
function bitTooHigh(x: Int) returns Int\n  return arrayGet(table(), x & 32)\nend\n\
function orTooHigh(x: Int) returns Int\n  return arrayGet(table(), (x & 31) | 32)\nend\n";

#[test]
fn masks_shifts_and_remainders_bound_indices_but_out_of_range_masks_still_trap() {
    let ir = emit_module_llvm_ir(&check_sal(MASK_SAL), None).expect("emit MASK_SAL");
    for name in ["maskGet", "orGet", "xorGet", "shrGet", "signedShr", "remMasked"] {
        let f = range_fn_ir(&ir, name);
        assert!(!f.contains("icmp uge"), "{name}: the index range is inside 0..32:\n{f}");
    }
    // `x % 32` may be negative, `x & 32` may be 32 and `| 32` always is: the trap stays.
    for name in ["remAny", "bitTooHigh", "orTooHigh"] {
        let f = range_fn_ir(&ir, name);
        assert!(f.contains("icmp uge i64"), "{name} must keep its bounds trap:\n{f}");
    }
    let cases: &[RangeCase] = &[
        ("maskGet", &[-1], RangeOutcome::V(93)),
        ("orGet", &[0], RangeOutcome::V(48)),
        ("xorGet", &[0x1F], RangeOutcome::V(45)),
        ("xorGet", &[-1], RangeOutcome::V(93)),
        ("shrGet", &[-1], RangeOutcome::V(93)),
        ("signedShr", &[i64::MIN], RangeOutcome::V(0)),
        ("signedShr", &[i64::MAX], RangeOutcome::V(93)),
        ("remMasked", &[1000], RangeOutcome::V(24)),
        ("remAny", &[33], RangeOutcome::V(3)),
        ("remAny", &[-1], RangeOutcome::Trap),
        ("bitTooHigh", &[31], RangeOutcome::V(0)),
        ("bitTooHigh", &[32], RangeOutcome::Trap),
        ("orTooHigh", &[0], RangeOutcome::Trap),
    ];
    range_check_cases("range_masks", MASK_SAL, cases);
}

const AFFINE_SAL: &str = "\
choice Dir\n  North\n  East\n  South\n  West\nend\n\
function pick(k: Int) returns Dir\n  if k == 0\n    return North\n  else if k == 1\n    return East\n  else if k == 2\n    return South\n  end\n  return West\nend\n\
function encode(d: Dir) returns Int\n  return match d\n    case North\n      10\n    case East\n      13\n    case South\n      16\n    case West\n      19\n  end\nend\n\
function encodeBad(d: Dir) returns Int\n  return match d\n    case North\n      0\n    case East\n      1\n    case South\n      5\n    case West\n      2\n  end\nend\n\
function encodeI(k: Int) returns Int\n  return encode(pick(k))\nend\n\
function encodeBadI(k: Int) returns Int\n  return encodeBad(pick(k))\nend\n";

#[test]
fn affine_enum_encodings_lower_to_arithmetic() {
    let ir = emit_module_llvm_ir(&check_sal(AFFINE_SAL), None).expect("emit AFFINE_SAL");
    let encode = range_fn_ir(&ir, "encode");
    assert!(!encode.contains("switch") && encode.contains("mul i64"), "10 + 3 * tag needs no switch:\n{encode}");
    assert!(range_fn_ir(&ir, "encodeBad").contains("switch"), "a non-affine encoding keeps its switch:\n{ir}");
    let cases: &[RangeCase] = &[
        ("encodeI", &[0], RangeOutcome::V(10)),
        ("encodeI", &[1], RangeOutcome::V(13)),
        ("encodeI", &[2], RangeOutcome::V(16)),
        ("encodeI", &[3], RangeOutcome::V(19)),
        ("encodeBadI", &[0], RangeOutcome::V(0)),
        ("encodeBadI", &[2], RangeOutcome::V(5)),
        ("encodeBadI", &[9], RangeOutcome::V(2)),
    ];
    range_check_cases("range_affine", AFFINE_SAL, cases);
}
