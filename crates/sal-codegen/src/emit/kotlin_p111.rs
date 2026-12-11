//! Phase 1.1.1 Kotlin lowering. Bitwise operators run on the `Long` widening of the operand
//! (sign-extended for signed types, zero-extended for unsigned ones) and truncate back with
//! `toByte()` / `toUInt()` / ..., which is exact two's complement for every width; shift
//! and rotate counts trap outside `0..bits`. Arrays are `Array<T>` deep-copied on every value
//! copy (see `kotlin_agg`) with bounds-checked indices.

#![forbid(unsafe_code)]

use super::TARGET;
use super::kotlin_expr::{emit_kt_expr, kt_to_method};
use crate::emit::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, CallArg, Expr, Span, TypeExpr};
use std::collections::BTreeMap;

/// Runtime helpers appended to the checked-arithmetic runtime.
pub const KT_P111_RT: &str = "\
private fun salCount(n: Long, bits: Int): Int {
    if (n < 0L || n >= bits.toLong()) throw ArithmeticException(\"SAL shift count out of range\")
    return n.toInt()
}
private fun salShl(a: Long, n: Long, bits: Int): Long = a shl salCount(n, bits)
private fun salShr(a: Long, n: Long, bits: Int, signed: Boolean): Long {
    val c = salCount(n, bits)
    return if (signed) a shr c else a ushr c
}
private fun salRot(a: Long, n: Long, bits: Int, left: Boolean): Long {
    val c = salCount(n, bits)
    val u = if (bits == 64) a else a and ((1L shl bits) - 1L)
    val back = (bits - c) % bits
    return if (left) (u shl c) or (u ushr back) else (u ushr c) or (u shl back)
}
private fun salIdx(i: Long, n: Int): Int {
    if (i < 0L || i >= n.toLong()) throw IndexOutOfBoundsException(\"SAL array index out of bounds\")
    return i.toInt()
}
private fun salAssert(c: Boolean) { if (!c) throw AssertionError(\"SAL assertion failed\") }

";

type Locals = BTreeMap<String, TypeExpr>;

// @sace-calls typed_or
// @sace-calls require_int
pub fn emit_kt_bitwise(
    (op, lhs, rhs): (BinOp, &Expr, &Expr),
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Result<String, EmitError> {
    let ty = ctx
        .binary_operand_type(op, lhs, rhs, expected, locals)
        .ok_or_else(|| unsupported(TARGET, format!("untyped `{op}` operands")))?;
    let w = ctx.require_int(&ty, TARGET, "bitwise operator")?;
    let shift = matches!(op, BinOp::Shl | BinOp::Shr);
    let count_ty = if shift { ctx.typed_or(rhs, &ty, locals) } else { ty.clone() };
    ctx.require_int(&count_ty, TARGET, "shift count")?;
    let l = emit_kt_expr(lhs, Some(&ty), ctx, locals)?;
    let r = emit_kt_expr(rhs, Some(&count_ty), ctx, locals)?;
    let (bits, back) = (w.bit_width(), kt_to_method(w));
    let wide = match op {
        BinOp::BitAnd => format!("(({l}).toLong() and ({r}).toLong())"),
        BinOp::BitOr => format!("(({l}).toLong() or ({r}).toLong())"),
        BinOp::BitXor => format!("(({l}).toLong() xor ({r}).toLong())"),
        BinOp::Shl => format!("salShl(({l}).toLong(), ({r}).toLong(), {bits})"),
        _ => format!("salShr(({l}).toLong(), ({r}).toLong(), {bits}, {})", w.is_signed()),
    };
    Ok(format!("{wide}.{back}()"))
}

// @sace-calls require_int
pub fn emit_kt_bit_not(
    inner: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Result<String, EmitError> {
    let hint = if inner.is_untyped_numeric() { expected.cloned() } else { None };
    let ty = hint
        .or_else(|| ctx.infer_expr_type(inner, locals))
        .ok_or_else(|| unsupported(TARGET, "untyped `~` operand"))?;
    let w = ctx.require_int(&ty, TARGET, "`~`")?;
    Ok(format!("({}).toLong().inv().{}()", emit_kt_expr(inner, Some(&ty), ctx, locals)?, kt_to_method(w)))
}

// @sace-calls array_parts
// @sace-calls infer_array_lit
pub fn emit_kt_array_lit(
    elements: &[Expr],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Result<String, EmitError> {
    let ty = expected
        .filter(|t| ctx.array_parts(t).is_some())
        .cloned()
        .or_else(|| ctx.infer_array_lit(elements, locals))
        .ok_or_else(|| unsupported(TARGET, "untyped array literal"))?;
    let (elem, size) = ctx.array_parts(&ty).ok_or_else(|| unsupported(TARGET, "array literal type"))?;
    if size != elements.len() {
        return Err(unsupported(TARGET, "array literal length mismatch"));
    }
    let mut vals = Vec::with_capacity(size);
    for e in elements {
        let raw = emit_kt_expr(e, Some(&elem), ctx, locals)?;
        vals.push(super::kotlin_call::kt_copy_if_record(e, &elem, raw, ctx));
    }
    Ok(format!("arrayOf<{}>({})", super::kt_type(&elem, ctx)?, vals.join(", ")))
}

/// `rotateLeft` / `rotateRight`, `arrayGet` / `arraySet` and `assert` / `assertEq`.
// @sace-calls typed_or
// @sace-calls rotate_type
// @sace-calls require_int
// @sace-calls array_parts
pub fn emit_kt_p111_call(
    callee: &str,
    args: &[CallArg],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Option<Result<String, EmitError>> {
    // @sace-calls emit_view_call
    if let Some(res) = crate::emit::p112_views::emit_view_call(TARGET, callee, args, ctx, locals, &mut |e, t, _| emit_kt_expr(e, t, ctx, locals)) {
        return Some(res);
    }
    let int = TypeExpr::named("Int");
    let run = || -> Result<String, EmitError> {
        match (callee, args) {
            ("rotateLeft" | "rotateRight", [value, count]) => {
                let ty = ctx.rotate_type(&value.expr, expected, locals);
                let count_ty = ctx.typed_or(&count.expr, &ty, locals);
                let w = ctx.require_int(&ty, TARGET, callee)?;
                ctx.require_int(&count_ty, TARGET, callee)?;
                let v = emit_kt_expr(&value.expr, Some(&ty), ctx, locals)?;
                let n = emit_kt_expr(&count.expr, Some(&count_ty), ctx, locals)?;
                let left = callee == "rotateLeft";
                Ok(format!("salRot(({v}).toLong(), ({n}).toLong(), {}, {left}).{}()", w.bit_width(), kt_to_method(w)))
            }
            ("arrayGet" | "arraySet", [arr, index, rest @ ..]) => {
                let arr_ty = ctx
                    .infer_expr_type(&arr.expr, locals)
                    .ok_or_else(|| unsupported(TARGET, format!("{callee} on unknown type")))?;
                let (elem, size) = ctx.array_parts(&arr_ty).ok_or_else(|| unsupported(TARGET, format!("{callee} on non-Array")))?;
                let index_ty = ctx.typed_or(&index.expr, &int, locals);
                ctx.require_int(&index_ty, TARGET, "array index")?;
                let place = emit_kt_expr(&arr.expr, None, ctx, locals)?;
                let i = emit_kt_expr(&index.expr, Some(&index_ty), ctx, locals)?;
                let slot = format!("({place})[salIdx(({i}).toLong(), {size})]");
                let Some(value) = rest.first() else { return Ok(slot) };
                let raw = emit_kt_expr(&value.expr, Some(&elem), ctx, locals)?;
                let v = super::kotlin_call::kt_copy_if_record(&value.expr, &elem, raw, ctx);
                Ok(format!("{slot} = {v}"))
            }
            ("assert" | "assertEq", [first, rest @ ..]) => {
                let cond = match rest {
                    // `==` types both sides by the non-literal one and compares aggregates by `salEq`.
                    [second] => {
                        let (lhs, rhs) = (Box::new(first.expr.clone()), Box::new(second.expr.clone()));
                        Expr::Binary { op: BinOp::Eq, lhs, rhs, span: Span::default() }
                    }
                    _ => first.expr.clone(),
                };
                Ok(format!("salAssert({})", emit_kt_expr(&cond, Some(&TypeExpr::named("Bool")), ctx, locals)?))
            }
            _ => Err(unsupported(TARGET, format!("call to `{callee}`"))),
        }
    };
    let builtin = ["rotateLeft", "rotateRight", "arrayGet", "arraySet", "assert", "assertEq"];
    builtin.contains(&callee).then(run)
}
