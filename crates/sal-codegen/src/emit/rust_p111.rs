//! Phase 1.1.1 Rust lowering: exact-width bitwise operators, checked shifts and rotates
//! (`wrapping_shl` / `rotate_left` after a `0 <= n < BITS` check), bounds-checked arrays
//! and assertions. Rust already evaluates operands left to right; only `arraySet`, whose
//! assignment would evaluate the value before the index, binds ordered temporaries (named
//! `__sal_*`, a prefix [`super::rust_ops::rs_ident`] reserves, so no user local is shadowed).

#![forbid(unsafe_code)]

use super::rust_expr::{RsFnState, TARGET, emit_rs_expr, emit_rs_place, rs_type};
use super::rust_runtime::{RsUses, rs_int_info};
use super::super::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, CallArg, Expr, Span, TypeExpr};
use sal_core::numeric::IntWidth;

/// Registers `sal_{shl,shr,rotl,rotr}_{T}_{C}`: traps unless `0 <= n < T::BITS`.
fn rs_shift_helper(uses: &mut RsUses, op: &str, w: IntWidth, cw: IntWidth) -> String {
    let ((t, _), (ct, _)) = (rs_int_info(w), rs_int_info(cw));
    let name = format!("sal_{op}_{t}_{ct}");
    let method = match op {
        "shl" => "wrapping_shl",
        "shr" => "wrapping_shr",
        "rotl" => "rotate_left",
        _ => "rotate_right",
    };
    uses.uses_trap = true;
    uses.p111_helpers.insert(format!(
        "fn {name}(a: {t}, n: {ct}) -> {t} {{ match <u32 as std::convert::TryFrom<{ct}>>::try_from(n) {{ Ok(c) if c < {t}::BITS => a.{method}(c), _ => sal_trap(\"sal: shift count out of range\") }} }}\n"
    ));
    name
}

/// Registers `sal_idx_{C}`: converts an index to `usize`, trapping unless `0 <= i < n`.
fn rs_index_helper(uses: &mut RsUses, cw: IntWidth) -> String {
    let (ct, _) = rs_int_info(cw);
    let name = format!("sal_idx_{ct}");
    uses.uses_trap = true;
    uses.p111_helpers.insert(format!(
        "fn {name}(i: {ct}, n: usize) -> usize {{ match <usize as std::convert::TryFrom<{ct}>>::try_from(i) {{ Ok(v) if v < n => v, _ => sal_trap(\"sal: array index out of bounds\") }} }}\n"
    ));
    name
}

// @sace-calls rs_shift_helper
// @sace-calls typed_or
// @sace-calls require_int
pub fn emit_rs_bitwise(
    (op, lhs, rhs): (BinOp, &Expr, &Expr),
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    let ty = ctx
        .binary_operand_type(op, lhs, rhs, expected, &st.locals)
        .ok_or_else(|| unsupported(TARGET, format!("untyped `{op}` operands")))?;
    let w = ctx.require_int(&ty, TARGET, "bitwise operator")?;
    let shift = matches!(op, BinOp::Shl | BinOp::Shr);
    let count_ty = if shift { ctx.typed_or(rhs, &ty, &st.locals) } else { ty.clone() };
    let cw = ctx.require_int(&count_ty, TARGET, "shift count")?;
    let l = emit_rs_expr(lhs, Some(&ty), ctx, st, uses)?;
    let r = emit_rs_expr(rhs, Some(&count_ty), ctx, st, uses)?;
    Ok(match op {
        BinOp::BitAnd => format!("({l} & {r})"),
        BinOp::BitOr => format!("({l} | {r})"),
        BinOp::BitXor => format!("({l} ^ {r})"),
        _ => format!("{}({l}, {r})", rs_shift_helper(uses, if op == BinOp::Shl { "shl" } else { "shr" }, w, cw)),
    })
}

// @sace-calls require_int
pub fn emit_rs_bit_not(
    inner: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    let hint = if inner.is_untyped_numeric() { expected.cloned() } else { None };
    let ty = hint
        .or_else(|| ctx.infer_expr_type(inner, &st.locals))
        .ok_or_else(|| unsupported(TARGET, "untyped `~` operand"))?;
    ctx.require_int(&ty, TARGET, "`~`")?;
    Ok(format!("(!{})", emit_rs_expr(inner, Some(&ty), ctx, st, uses)?))
}

// @sace-calls array_parts
// @sace-calls infer_array_lit
pub fn emit_rs_array_lit(
    elements: &[Expr],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    let ty = expected
        .filter(|t| matches!(ctx.resolve_base(t), TypeExpr::Array { .. }))
        .cloned()
        .or_else(|| ctx.infer_array_lit(elements, &st.locals))
        .ok_or_else(|| unsupported(TARGET, "untyped array literal"))?;
    let (elem, size) = ctx.array_parts(&ty).ok_or_else(|| unsupported(TARGET, "array literal type"))?;
    if size != elements.len() {
        return Err(unsupported(TARGET, "array literal length mismatch"));
    }
    let vals: Result<Vec<String>, EmitError> =
        elements.iter().map(|e| emit_rs_expr(e, Some(&elem), ctx, st, uses)).collect();
    Ok(format!("[{}]", vals?.join(", ")))
}

/// `rotateLeft` / `rotateRight`, `arrayGet` / `arraySet` and `assert` / `assertEq`.
// @sace-calls rs_shift_helper
// @sace-calls rs_index_helper
// @sace-calls typed_or
// @sace-calls rotate_type
// @sace-calls array_parts
// @sace-calls require_int
pub fn emit_rs_p111_call(
    callee: &str,
    args: &[CallArg],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Option<Result<String, EmitError>> {
    // @sace-calls is_view_or_text
    if super::super::p112_views::is_view_or_text(callee) {
        uses.uses_trap = true;
        uses.p111_helpers.insert(super::super::p112_views::RUST_VIEWS.to_string());
        let mut emit = |e: &Expr, t: Option<&TypeExpr>, place: bool| if place { emit_rs_place(e, ctx, st, uses) } else { emit_rs_expr(e, t, ctx, st, uses) };
        // @sace-calls emit_view_call
        return super::super::p112_views::emit_view_call(TARGET, callee, args, ctx, &st.locals, &mut emit);
    }
    let int = TypeExpr::named("Int");
    let mut run = || -> Result<String, EmitError> {
        match (callee, args) {
            ("rotateLeft" | "rotateRight", [value, count]) => {
                let ty = ctx.rotate_type(&value.expr, expected, &st.locals);
                let count_ty = ctx.typed_or(&count.expr, &ty, &st.locals);
                let (w, cw) = (ctx.require_int(&ty, TARGET, callee)?, ctx.require_int(&count_ty, TARGET, callee)?);
                let v = emit_rs_expr(&value.expr, Some(&ty), ctx, st, uses)?;
                let n = emit_rs_expr(&count.expr, Some(&count_ty), ctx, st, uses)?;
                Ok(format!("{}({v}, {n})", rs_shift_helper(uses, if callee == "rotateLeft" { "rotl" } else { "rotr" }, w, cw)))
            }
            ("arrayGet" | "arraySet", [arr, index, rest @ ..]) => {
                let arr_ty = ctx
                    .infer_expr_type(&arr.expr, &st.locals)
                    .ok_or_else(|| unsupported(TARGET, format!("{callee} on unknown type")))?;
                let (elem, size) = ctx.array_parts(&arr_ty).ok_or_else(|| unsupported(TARGET, format!("{callee} on non-Array")))?;
                let index_ty = ctx.typed_or(&index.expr, &int, &st.locals);
                let check = rs_index_helper(uses, ctx.require_int(&index_ty, TARGET, "array index")?);
                let place = emit_rs_place(&arr.expr, ctx, st, uses)?;
                let i = emit_rs_expr(&index.expr, Some(&index_ty), ctx, st, uses)?;
                let Some(value) = rest.first() else {
                    return Ok(format!("({place}[{check}({i}, {size})]).clone()"));
                };
                let v = emit_rs_expr(&value.expr, Some(&elem), ctx, st, uses)?;
                let et = rs_type(&elem, ctx, uses)?;
                // `__sal_*` never names a user local: `rs_ident` escapes that prefix.
                Ok(format!("{{ let __sal_ai = {check}({i}, {size}); let __sal_av: {et} = {v}; {place}[__sal_ai] = __sal_av; }}"))
            }
            ("assert" | "assertEq", [first, rest @ ..]) => {
                let cond = match rest {
                    [second] => {
                        let (lhs, rhs) = (Box::new(first.expr.clone()), Box::new(second.expr.clone()));
                        Expr::Binary { op: BinOp::Eq, lhs, rhs, span: Span::default() }
                    }
                    _ => first.expr.clone(),
                };
                let c = emit_rs_expr(&cond, Some(&TypeExpr::named("Bool")), ctx, st, uses)?;
                uses.uses_trap = true;
                uses.p111_helpers.insert("fn sal_assert(c: bool) { if !c { sal_trap(\"sal: assertion failed\") } }\n".to_string());
                Ok(format!("sal_assert({c})"))
            }
            _ => Err(unsupported(TARGET, format!("call to `{callee}`"))),
        }
    };
    matches!(callee, "rotateLeft" | "rotateRight" | "arrayGet" | "arraySet" | "assert" | "assertEq").then(&mut run)
}
