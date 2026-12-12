//! Trap-code parity for checked division (`F10`): signed `MIN / -1` and `MIN % -1` are an
//! *overflow* (`TRAP_OVERFLOW`, code 1) everywhere, and only `b == 0` is `TRAP_DIV_ZERO`
//! (code 2). The reference is `sal_core::numeric::IntWidth::checked_div` / `checked_rem`
//! (mirrored by Lean `SAL.Numeric.checkedDiv` / `checkedRem`); the LLVM backend must branch
//! each guard to the matching `@.sal.trap(i32 code)` stub. The Cranelift AOT codes are pinned
//! by the crate-internal `jit::trap_code_tests`, and runtime trapping (all backends, including
//! WASM `unreachable`) by `mir_llvm_parity` and `wasm_parity`.

mod common;

use common::check_sal;
use sal_core::numeric::{ArithError, IntWidth};
use sal_mir::mir::{TRAP_DIV_ZERO, TRAP_OVERFLOW};
use sal_native::emit_module_llvm_ir;

const DIV_SAL: &str = "\
function divI64(a: Int, b: Int) returns Int\n  return a / b\nend\n\
function remI64(a: Int, b: Int) returns Int\n  return a % b\nend\n\
function divI8(a: Int8, b: Int8) returns Int8\n  return a / b\nend\n\
function remI32(a: Int32, b: Int32) returns Int32\n  return a % b\nend\n\
function divU32(a: UInt32, b: UInt32) returns UInt32\n  return a / b\nend\n";

/// The text of the `define` of `name` up to its closing brace.
fn llvm_fn<'a>(ir: &'a str, name: &str) -> &'a str {
    let head = format!("@\"{name}\"(");
    let start = ir
        .match_indices("define ")
        .map(|(i, _)| i)
        .find(|&i| ir[i..].lines().next().is_some_and(|l| l.contains(&head)))
        .unwrap_or_else(|| panic!("no define for `{name}`:\n{ir}"));
    let end = ir[start..].find("\n}\n").map_or(ir.len(), |e| start + e);
    &ir[start..end]
}

#[test]
fn core_reference_semantics_min_div_neg_one_is_overflow() {
    for w in [IntWidth::Int8, IntWidth::Int16, IntWidth::Int32, IntWidth::Int64] {
        let min = w.min_val();
        assert_eq!(w.checked_div(min, -1), Err(ArithError::Overflow), "{w:?} MIN / -1");
        assert_eq!(w.checked_rem(min, -1), Err(ArithError::Overflow), "{w:?} MIN % -1");
        assert_eq!(w.checked_div(min, 0), Err(ArithError::DivByZero), "{w:?} MIN / 0");
        assert_eq!(w.checked_rem(7, 0), Err(ArithError::DivByZero), "{w:?} 7 % 0");
        assert_eq!(w.checked_div(min, 1), Ok(min), "{w:?} MIN / 1");
        assert_eq!(w.checked_rem(min + 1, -1), Ok(0), "{w:?} (MIN + 1) % -1");
    }
    assert_eq!((TRAP_OVERFLOW, TRAP_DIV_ZERO), (1, 2));
}

#[test]
fn llvm_min_div_neg_one_branches_to_overflow_trap() {
    let ir = emit_module_llvm_ir(&check_sal(DIV_SAL), None).expect("emit DIV_SAL");
    let overflow = format!("@.sal.trap(i32 {TRAP_OVERFLOW})");
    let div_zero = format!("@.sal.trap(i32 {TRAP_DIV_ZERO})");
    for name in ["divI64", "remI64", "divI8", "remI32"] {
        let f = llvm_fn(&ir, name);
        assert!(f.contains(&div_zero), "{name}: `b == 0` must trap TRAP_DIV_ZERO:\n{f}");
        assert!(f.contains(&overflow), "{name}: `MIN / -1` must trap TRAP_OVERFLOW:\n{f}");
    }
    let unsigned = llvm_fn(&ir, "divU32");
    assert!(unsigned.contains(&div_zero), "divU32 must still guard `b == 0`:\n{unsigned}");
    assert!(!unsigned.contains(&overflow), "unsigned division cannot overflow:\n{unsigned}");
}
