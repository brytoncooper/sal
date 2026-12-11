//! Phase 1.1.1 Swift lowering: exact `&` / `|` / `^` / `~`, checked shifts and rotates
//! (generic helpers trap unless `0 <= n < T.bitWidth`, then use the masking `&<<` / `&>>`,
//! which are arithmetic for signed and logical for unsigned values), bounds-checked
//! value-type arrays and `preconditionFailure` assertions.

#![forbid(unsafe_code)]

use super::TARGET;
use super::swift_expr::emit_swift_expr;
use crate::emit::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, CallArg, Expr, Span, TypeExpr};
use std::collections::BTreeMap;

/// Generic runtime helpers appended to the integer runtime.
pub const SWIFT_P111_RT: &str = "\
private func salCount<C: BinaryInteger>(_ n: C, _ bits: Int) -> Int {
    guard n >= 0 && n < bits else { preconditionFailure(\"SAL shift count out of range\") }
    return Int(n)
}
private func salShl<T: FixedWidthInteger, C: BinaryInteger>(_ a: T, _ n: C) -> T { return a &<< salCount(n, T.bitWidth) }
private func salShr<T: FixedWidthInteger, C: BinaryInteger>(_ a: T, _ n: C) -> T { return a &>> salCount(n, T.bitWidth) }
private func salRot<T: FixedWidthInteger, C: BinaryInteger>(_ a: T, _ n: C, left: Bool) -> T {
    let c = salCount(n, T.bitWidth)
    if c == 0 { return a }
    let u = T.Magnitude(truncatingIfNeeded: a)
    let r = left ? (u &<< c) | (u &>> (T.bitWidth - c)) : (u &>> c) | (u &<< (T.bitWidth - c))
    return T(truncatingIfNeeded: r)
}
private func salIdx<C: BinaryInteger>(_ i: C, _ n: Int) -> Int {
    guard i >= 0 && i < n else { preconditionFailure(\"SAL array index out of bounds\") }
    return Int(i)
}
private func salAssert(_ c: Bool) { if !c { preconditionFailure(\"SAL assertion failed\") } }

";

type Locals = BTreeMap<String, TypeExpr>;

// @sace-calls typed_or
// @sace-calls require_int
pub fn emit_swift_bitwise(
    (op, lhs, rhs): (BinOp, &Expr, &Expr),
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Result<String, EmitError> {
    let ty = ctx
        .binary_operand_type(op, lhs, rhs, expected, locals)
        .ok_or_else(|| unsupported(TARGET, format!("untyped `{op}` operands")))?;
    ctx.require_int(&ty, TARGET, "bitwise operator")?;
    let shift = matches!(op, BinOp::Shl | BinOp::Shr);
    let count_ty = if shift { ctx.typed_or(rhs, &ty, locals) } else { ty.clone() };
    ctx.require_int(&count_ty, TARGET, "shift count")?;
    let l = emit_swift_expr(lhs, Some(&ty), ctx, locals)?;
    let r = emit_swift_expr(rhs, Some(&count_ty), ctx, locals)?;
    Ok(match op {
        BinOp::BitAnd => format!("(({l}) & ({r}))"),
        BinOp::BitOr => format!("(({l}) | ({r}))"),
        BinOp::BitXor => format!("(({l}) ^ ({r}))"),
        BinOp::Shl => format!("salShl({l}, {r})"),
        _ => format!("salShr({l}, {r})"),
    })
}

// @sace-calls require_int
pub fn emit_swift_bit_not(
    inner: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Result<String, EmitError> {
    let hint = if inner.is_untyped_numeric() { expected.cloned() } else { None };
    let ty = hint
        .or_else(|| ctx.infer_expr_type(inner, locals))
        .ok_or_else(|| unsupported(TARGET, "untyped `~` operand"))?;
    ctx.require_int(&ty, TARGET, "`~`")?;
    Ok(format!("(~({}))", emit_swift_expr(inner, Some(&ty), ctx, locals)?))
}

// @sace-calls array_parts
// @sace-calls infer_array_lit
pub fn emit_swift_array_lit(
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
        elements.iter().map(|e| emit_swift_expr(e, Some(&elem), ctx, locals)).collect();
    Ok(format!("[{}]", vals?.join(", ")))
}

/// `rotateLeft` / `rotateRight`, `arrayGet` / `arraySet` and `assert` / `assertEq`.
// @sace-calls typed_or
// @sace-calls rotate_type
// @sace-calls require_int
// @sace-calls array_parts
pub fn emit_swift_p111_call(
    callee: &str,
    args: &[CallArg],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Option<Result<String, EmitError>> {
    let int = TypeExpr::named("Int");
    let run = || -> Result<String, EmitError> {
        match (callee, args) {
            ("rotateLeft" | "rotateRight", [value, count]) => {
                let ty = ctx.rotate_type(&value.expr, expected, locals);
                let count_ty = ctx.typed_or(&count.expr, &ty, locals);
                ctx.require_int(&ty, TARGET, callee)?;
                ctx.require_int(&count_ty, TARGET, callee)?;
                let v = emit_swift_expr(&value.expr, Some(&ty), ctx, locals)?;
                let n = emit_swift_expr(&count.expr, Some(&count_ty), ctx, locals)?;
                Ok(format!("salRot({v}, {n}, left: {})", callee == "rotateLeft"))
            }
            ("arrayGet" | "arraySet", [arr, index, rest @ ..]) => {
                let arr_ty = ctx
                    .infer_expr_type(&arr.expr, locals)
                    .ok_or_else(|| unsupported(TARGET, format!("{callee} on unknown type")))?;
                let (elem, size) = ctx.array_parts(&arr_ty).ok_or_else(|| unsupported(TARGET, format!("{callee} on non-Array")))?;
                let index_ty = ctx.typed_or(&index.expr, &int, locals);
                ctx.require_int(&index_ty, TARGET, "array index")?;
                let place = emit_swift_expr(&arr.expr, None, ctx, locals)?;
                let slot = format!("{place}[salIdx({}, {size})]", emit_swift_expr(&index.expr, Some(&index_ty), ctx, locals)?);
                match rest.first() {
                    Some(value) => Ok(format!("{slot} = {}", emit_swift_expr(&value.expr, Some(&elem), ctx, locals)?)),
                    None => Ok(format!("({slot})")),
                }
            }
            ("assert" | "assertEq", [first, rest @ ..]) => {
                let cond = match rest {
                    [second] => {
                        let (lhs, rhs) = (Box::new(first.expr.clone()), Box::new(second.expr.clone()));
                        Expr::Binary { op: BinOp::Eq, lhs, rhs, span: Span::default() }
                    }
                    _ => first.expr.clone(),
                };
                Ok(format!("salAssert({})", emit_swift_expr(&cond, Some(&TypeExpr::named("Bool")), ctx, locals)?))
            }
            _ => Err(unsupported(TARGET, format!("call to `{callee}`"))),
        }
    };
    let builtin = ["rotateLeft", "rotateRight", "arrayGet", "arraySet", "assert", "assertEq"];
    builtin.contains(&callee).then(run)
}
