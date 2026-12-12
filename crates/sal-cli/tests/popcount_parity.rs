//! `popCount(x)`: the set bits of `x`'s two's-complement width-bit pattern as `Int`, never a
//! trap. Every integer width is checked on 0, -1 / MAX, MIN, powers of two and alternating
//! bits across the JIT, LLVM `-O3` / `-Oz`, AOT, WASM and Lean, and LLVM must lower it to
//! the `llvm.ctpop` intrinsic (one `CNT` / `POPCNT`).

mod backend_parity;

use backend_parity::{Case, checked, run_all_backends};
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object};

const POPCOUNT_SAL: &str = "\
function pcI8(x: Int) returns Int\n  return popCount(x as Int8)\nend\n\
function pcU8(x: Int) returns Int\n  return popCount(x as UInt8)\nend\n\
function pcI16(x: Int) returns Int\n  return popCount(x as Int16)\nend\n\
function pcU16(x: Int) returns Int\n  return popCount(x as UInt16)\nend\n\
function pcI32(x: Int) returns Int\n  return popCount(x as Int32)\nend\n\
function pcU32(x: Int) returns Int\n  return popCount(x as UInt32)\nend\n\
function pcI64(x: Int64) returns Int\n  return popCount(x)\nend\n\
function pcInt(x: Int) returns Int\n  return popCount(x)\nend\n\
function pcU64(x: Int) returns Int\n  return popCount(x as UInt64)\nend\n\
function pcU64Not(x: Int) returns Int\n  return popCount(~(x as UInt64))\nend\n\
function pcLits() returns Int\n  let a: Int8 = -128\n  let b: UInt16 = 43690\n\
  return popCount(a) * 10000 + popCount(b) * 100 + popCount(0 - 1)\nend\n\
function pcLoop(n: Int) returns Int\n  var total = 0\n  for i in 0..n\n    total = total + popCount(i)\n  end\n  return total\nend\n";

/// Reference: set bits of `v` truncated to `bits`.
fn ones(v: i64, bits: u32) -> i64 {
    let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
    i64::from((v.cast_unsigned() & mask).count_ones())
}

fn signed_edges(bits: u32) -> Vec<i64> {
    let min = i64::MIN >> (64 - bits);
    let max = !min;
    let alt = 0x5555_5555_5555_5555_i64 & max;
    let mut v = vec![0, 1, -1, min, max, alt, -alt - 1, 2, 1 << (bits - 2), -(1 << (bits - 2))];
    v.dedup();
    v
}

fn unsigned_edges(bits: u32) -> Vec<i64> {
    let max = if bits == 64 { i64::MAX } else { (1i64 << bits) - 1 };
    let alt = 0x5555_5555_5555_5555_i64 & max;
    vec![0, 1, max, alt, max ^ alt, 1 << (bits - 1).min(62), 2, 1 << (bits / 2)]
}

fn cases() -> Vec<Case> {
    let mut out = Vec::new();
    for (name, bits) in [("pcI8", 8), ("pcI16", 16), ("pcI32", 32), ("pcI64", 64), ("pcInt", 64)] {
        out.extend(signed_edges(bits).into_iter().map(|v| (name, vec![v], ones(v, bits))));
    }
    for (name, bits) in [("pcU8", 8), ("pcU16", 16), ("pcU32", 32), ("pcU64", 64)] {
        out.extend(unsigned_edges(bits).into_iter().map(|v| (name, vec![v], ones(v, bits))));
    }
    for v in [0, 1, 0x5555_5555_5555_5555, i64::MAX] {
        out.push(("pcU64Not", vec![v], ones(!v, 64)));
    }
    out.push(("pcLits", vec![], 10_000 + 800 + 64));
    let reference: i64 = (0..1000_i64).map(|i| ones(i, 64)).sum();
    out.push(("pcLoop", vec![1000], reference));
    out.push(("pcLoop", vec![0], 0));
    out
}

#[test]
fn popcount_matches_reference_on_every_backend() {
    let cases = cases();
    assert!(cases.len() > 60, "{}", cases.len());
    let report = run_all_backends("popcount", POPCOUNT_SAL, &cases);
    for ir in [&report.ir_o3, &report.ir_oz].into_iter().filter(|ir| !ir.is_empty()) {
        for w in ["i8", "i16", "i32", "i64"] {
            assert!(ir.contains(&format!("@\"llvm.ctpop.{w}\"")), "missing llvm.ctpop.{w}:\n{ir}");
        }
    }
}

#[test]
fn popcount_emits_ctpop_ir_without_traps() {
    let module = checked("function f(x: UInt64) returns Int\n  return popCount(x)\nend\n");
    let options = LlvmBuildOptions { opt: LlvmOptLevel::O3, entries: Some(vec!["f".into()]), ..LlvmBuildOptions::default() };
    let Ok(art) = compile_module_llvm_object(&module, &options) else {
        eprintln!("skipping: no clang");
        return;
    };
    let body = art.ir.split("define").find(|d| d.contains("@\"f\"(")).unwrap_or_default();
    assert!(body.contains("@\"llvm.ctpop.i64\""), "{}", art.ir);
    assert!(!body.contains("sal_trap") && !body.contains("llvm.trap"), "popCount must never trap:\n{body}");
}

#[test]
fn popcount_rejects_non_integers_and_bad_arity() {
    for (src, needle) in [
        ("function f(x: Bool) returns Int\n  return popCount(x)\nend\n", "requires an integer value"),
        ("function f(x: Float) returns Int\n  return popCount(x)\nend\n", "requires an integer value"),
        ("function f(x: Int) returns Int\n  return popCount(x, x)\nend\n", "expects 1 argument"),
        ("function f(x: Int) returns Int8\n  return popCount(x)\nend\n", "Int8"),
    ] {
        let module = sal_core::parse_module(src).expect("parse");
        let err = sal_core::check_module(&module).expect_err(src);
        let err = format!("{err:?}");
        assert!(err.contains(needle), "{src}: {err}");
    }
}
