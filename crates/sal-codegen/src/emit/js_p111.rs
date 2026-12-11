//! Phase 1.1.1 JavaScript lowering. Every SAL integer is a `BigInt`, so `&` / `|` / `^`
//! are already exact two's complement; `~` on unsigned values and `<<` re-wrap through
//! `BigInt.asUintN` / `asIntN`, shift and rotate counts trap outside `0..bits`, arrays
//! are JS arrays with value semantics (cloned on copy) and bounds-checked indices.

#![forbid(unsafe_code)]

use super::js_expr::emit_js_expr;
use super::js_runtime::{TARGET, is_composite_ty, is_fresh_ctor};
use super::super::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, CallArg, Expr, Span, TypeExpr};
use std::collections::BTreeMap;

/// Runtime helpers appended to the integer / MVS preamble.
pub const JS_P111_PREAMBLE: &str = "\
function salWrap(v, bits, signed) { return signed ? BigInt.asIntN(bits, v) : BigInt.asUintN(bits, v); }
function salCount(n, bits) {
  if (n < 0n || n >= BigInt(bits)) throw new RangeError(\"SAL shift count out of range\");
  return n;
}
function salShl(a, n, bits, signed) { return salWrap(a << salCount(n, bits), bits, signed); }
function salShr(a, n, bits) { return a >> salCount(n, bits); }
function salRot(a, n, bits, signed, left) {
  const c = salCount(n, bits), b = BigInt(bits), u = BigInt.asUintN(bits, a);
  const r = left ? (u << c) | (u >> ((b - c) % b)) : (u >> c) | (u << ((b - c) % b));
  return salWrap(r, bits, signed);
}
function salIndex(i, n) {
  if (i < 0n || i >= BigInt(n)) throw new RangeError(\"SAL array index out of bounds\");
  return Number(i);
}
function salAssert(c) { if (!c) throw new Error(\"SAL assertion failed\"); }
";

type Locals = BTreeMap<String, TypeExpr>;

// @sace-calls typed_or
// @sace-calls require_int
pub fn emit_js_bitwise(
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
    let l = emit_js_expr(lhs, Some(&ty), ctx, locals)?;
    let r = emit_js_expr(rhs, Some(&count_ty), ctx, locals)?;
    let (bits, signed) = (w.bit_width(), w.is_signed());
    Ok(match op {
        BinOp::BitAnd => format!("({l} & {r})"),
        BinOp::BitOr => format!("({l} | {r})"),
        BinOp::BitXor => format!("({l} ^ {r})"),
        BinOp::Shl => format!("salShl({l}, {r}, {bits}, {signed})"),
        _ => format!("salShr({l}, {r}, {bits})"),
    })
}

// @sace-calls require_int
pub fn emit_js_bit_not(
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
    let v = emit_js_expr(inner, Some(&ty), ctx, locals)?;
    Ok(if w.is_signed() { format!("(~{v})") } else { format!("BigInt.asUintN({}, ~{v})", w.bit_width()) })
}

/// A copy of `expr` for a composite `ty` (fresh constructors and literals are already unshared).
fn owned(rendered: String, expr: &Expr, ty: &TypeExpr, ctx: &EmitContext) -> String {
    if is_composite_ty(ty, ctx) && !is_fresh_ctor(expr, ctx) {
        format!("salClone({rendered})")
    } else {
        rendered
    }
}

// @sace-calls array_parts
// @sace-calls infer_array_lit
// @sace-calls owned
pub fn emit_js_array_lit(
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
    let vals: Result<Vec<String>, EmitError> =
        elements.iter().map(|e| Ok(owned(emit_js_expr(e, Some(&elem), ctx, locals)?, e, &elem, ctx))).collect();
    Ok(format!("[{}]", vals?.join(", ")))
}

/// `rotateLeft` / `rotateRight`, `arrayGet` / `arraySet` / `arrayLength`, `assert` / `assertEq`.
// @sace-calls typed_or
// @sace-calls rotate_type
// @sace-calls require_int
// @sace-calls array_parts
// @sace-calls owned
pub fn emit_js_p111_call(
    callee: &str,
    args: &[CallArg],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Option<Result<String, EmitError>> {
    // @sace-calls emit_view_call
    if let Some(res) = super::super::p112_views::emit_view_call(TARGET, callee, args, ctx, locals, &mut |e, t, _| emit_js_expr(e, t, ctx, locals)) {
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
                let v = emit_js_expr(&value.expr, Some(&ty), ctx, locals)?;
                let n = emit_js_expr(&count.expr, Some(&count_ty), ctx, locals)?;
                Ok(format!("salRot({v}, {n}, {}, {}, {})", w.bit_width(), w.is_signed(), callee == "rotateLeft"))
            }
            ("arrayLength" | "arrayGet" | "arraySet", [arr, rest @ ..]) => {
                let arr_ty = ctx
                    .infer_expr_type(&arr.expr, locals)
                    .ok_or_else(|| unsupported(TARGET, format!("{callee} on unknown type")))?;
                let (elem, size) = ctx.array_parts(&arr_ty).ok_or_else(|| unsupported(TARGET, format!("{callee} on non-Array")))?;
                let place = emit_js_expr(&arr.expr, None, ctx, locals)?;
                let Some(index) = rest.first() else {
                    // A non-place operand (e.g. a call) is still evaluated for its effects.
                    return Ok(if arr.expr.place_path().is_some() { format!("{size}n") } else { format!("({place}, {size}n)") });
                };
                let index_ty = ctx.typed_or(&index.expr, &int, locals);
                ctx.require_int(&index_ty, TARGET, "array index")?;
                let slot = format!("{place}[salIndex({}, {size})]", emit_js_expr(&index.expr, Some(&index_ty), ctx, locals)?);
                let Some(value) = rest.get(1) else { return Ok(slot) };
                let v = owned(emit_js_expr(&value.expr, Some(&elem), ctx, locals)?, &value.expr, &elem, ctx);
                Ok(format!("({slot} = {v})"))
            }
            ("assert" | "assertEq", [first, rest @ ..]) => {
                let cond = match rest {
                    [second] => {
                        let (lhs, rhs) = (Box::new(first.expr.clone()), Box::new(second.expr.clone()));
                        Expr::Binary { op: BinOp::Eq, lhs, rhs, span: Span::default() }
                    }
                    _ => first.expr.clone(),
                };
                Ok(format!("salAssert({})", emit_js_expr(&cond, Some(&TypeExpr::named("Bool")), ctx, locals)?))
            }
            _ => Err(unsupported(TARGET, format!("call to `{callee}`"))),
        }
    };
    let builtin = ["rotateLeft", "rotateRight", "arrayLength", "arrayGet", "arraySet", "assert", "assertEq"];
    builtin.contains(&callee).then(run)
}
