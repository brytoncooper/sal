//! Phase 1.1.1 WGSL lowering: bitwise operators, checked shifts and rotates, array literals,
//! bounds-checked `arrayGet` / `arraySet` and `assert` / `assertEq`. WGSL is 32-bit only, so
//! these accept `Int32` / `UInt32` (untyped literals default to `Int32`). Like the arithmetic
//! helpers, a failed check sets `sal_fault`, which the host reports as a trap.

use super::super::p111_walk::is_loose;
use super::super::{EmitContext, EmitError, unsupported};
use super::wgsl_edit::{WgslOperand, is_pure_wgsl_literal, sequence_wgsl_operands};
use super::wgsl_rt::{WgslHelper, WgslScalar, wgsl_scalar_of, wgsl_scalar_sal_type};
use super::{TARGET, WgslFnState, WgslSetup, emit_wgsl_expr, wgsl_type};
use sal_core::ast::{BinOp, CallArg, Expr, TypeExpr};
use std::collections::BTreeSet;

/// Runtime helpers for the Phase 1.1.1 constructs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum WgslP111 {
    CountI32,
    CountU32,
    IndexI32,
    IndexU32,
    RotlI32,
    RotrI32,
    RotlU32,
    RotrU32,
    Assert,
}

pub const fn wgsl_p111_name(helper: WgslP111) -> &'static str {
    match helper {
        WgslP111::CountI32 => "sal_count_i32",
        WgslP111::CountU32 => "sal_count_u32",
        WgslP111::IndexI32 => "sal_index_i32",
        WgslP111::IndexU32 => "sal_index_u32",
        WgslP111::RotlI32 => "sal_rotl_i32",
        WgslP111::RotrI32 => "sal_rotr_i32",
        WgslP111::RotlU32 => "sal_rotl_u32",
        WgslP111::RotrU32 => "sal_rotr_u32",
        WgslP111::Assert => "sal_assert",
    }
}

/// WGSL source of `helper`. Counts are checked first, so the rotates see `0 <= n < 32`.
pub const fn wgsl_p111_body(helper: WgslP111) -> &'static str {
    match helper {
        WgslP111::CountI32 => "\
fn sal_count_i32(n: i32) -> u32 {
    if (n < 0i || n >= 32i) { sal_fault = 1u; return 0u; }
    return u32(n);
}\n\n",
        WgslP111::CountU32 => "\
fn sal_count_u32(n: u32) -> u32 {
    if (n >= 32u) { sal_fault = 1u; return 0u; }
    return n;
}\n\n",
        WgslP111::IndexI32 => "\
fn sal_index_i32(i: i32, n: u32) -> u32 {
    if (i < 0i || u32(i) >= n) { sal_fault = 1u; return 0u; }
    return u32(i);
}\n\n",
        WgslP111::IndexU32 => "\
fn sal_index_u32(i: u32, n: u32) -> u32 {
    if (i >= n) { sal_fault = 1u; return 0u; }
    return i;
}\n\n",
        WgslP111::RotlI32 => "\
fn sal_rotl_i32(a: i32, n: u32) -> i32 {
    let u: u32 = bitcast<u32>(a);
    return bitcast<i32>((u << n) | (u >> ((32u - n) % 32u)));
}\n\n",
        WgslP111::RotrI32 => "\
fn sal_rotr_i32(a: i32, n: u32) -> i32 {
    let u: u32 = bitcast<u32>(a);
    return bitcast<i32>((u >> n) | (u << ((32u - n) % 32u)));
}\n\n",
        WgslP111::RotlU32 => "\
fn sal_rotl_u32(a: u32, n: u32) -> u32 {
    return (a << n) | (a >> ((32u - n) % 32u));
}\n\n",
        WgslP111::RotrU32 => "\
fn sal_rotr_u32(a: u32, n: u32) -> u32 {
    return (a >> n) | (a << ((32u - n) % 32u));
}\n\n",
        WgslP111::Assert => "\
fn sal_assert(c: bool) {
    if (!c) { sal_fault = 1u; }
}\n\n",
    }
}

/// 32-bit integer scalar and its SAL type for `ty`; an untyped `Int` literal becomes `Int32`.
fn wgsl_int(ty: &TypeExpr, ctx: &EmitContext, what: &str) -> Result<(WgslScalar, TypeExpr), EmitError> {
    if matches!(ctx.resolve_base(ty), TypeExpr::Named(n) if n == "Int") {
        return Ok((WgslScalar::I32, TypeExpr::named("Int32")));
    }
    match wgsl_scalar_of(Some(ty), ctx) {
        Some(s @ (WgslScalar::I32 | WgslScalar::U32)) => Ok((s, wgsl_scalar_sal_type(s))),
        _ => Err(unsupported(TARGET, format!("{what} on `{ty}` (WGSL integers are 32-bit)"))),
    }
}

fn wgsl_use(helper: WgslP111, args: &str, helpers: &mut BTreeSet<WgslHelper>, setup: &mut WgslSetup) -> String {
    helpers.insert(WgslHelper::P111(helper));
    setup.call(format!("{}({args})", wgsl_p111_name(helper)))
}

/// Emits `items` left to right with their expected types, sequencing calls into temporaries.
fn wgsl_operands(
    items: &[(&Expr, &TypeExpr)],
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
    helpers: &mut BTreeSet<WgslHelper>,
    setup: &mut WgslSetup,
) -> Result<Vec<String>, EmitError> {
    let (mut values, mut ops) = (Vec::with_capacity(items.len()), Vec::with_capacity(items.len()));
    for &(expr, ty) in items {
        let (calls, user_calls) = (setup.calls, setup.user_calls);
        values.push(emit_wgsl_expr(expr, Some(ty), ctx, st, helpers, setup)?);
        ops.push(WgslOperand {
            ty: Some(ty),
            pos: setup.statements.len(),
            had_call: setup.calls > calls,
            had_user_call: setup.user_calls > user_calls,
            is_literal: is_pure_wgsl_literal(expr),
            is_edit: false,
        });
    }
    sequence_wgsl_operands(setup, &mut values, &ops, ctx, st)?;
    Ok(values)
}

/// A shift or rotate count of type `count_ty`, checked to `0 <= n < 32` and converted to `u32`.
// @sace-calls wgsl_use
fn wgsl_count(count_ty: &TypeExpr, value: &str, ctx: &EmitContext, helpers: &mut BTreeSet<WgslHelper>, setup: &mut WgslSetup) -> String {
    let helper = if wgsl_scalar_of(Some(count_ty), ctx) == Some(WgslScalar::U32) { WgslP111::CountU32 } else { WgslP111::CountI32 };
    wgsl_use(helper, value, helpers, setup)
}

/// `& | ^` map directly; `<< >>` check the count (`>>` is arithmetic on `i32`, logical on `u32`).
// @sace-calls wgsl_int
// @sace-calls wgsl_operands
// @sace-calls wgsl_count
pub(super) fn emit_wgsl_bitwise(
    (op, lhs, rhs): (BinOp, &Expr, &Expr),
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
    helpers: &mut BTreeSet<WgslHelper>,
    setup: &mut WgslSetup,
) -> Result<String, EmitError> {
    let ty = ctx.binary_operand_type(op, lhs, rhs, expected, &st.locals).unwrap_or_else(|| TypeExpr::named("Int"));
    let (_, ty) = wgsl_int(&ty, ctx, "bitwise operator")?;
    let shift = matches!(op, BinOp::Shl | BinOp::Shr);
    let count_ty = if shift { wgsl_int(&ctx.typed_or(rhs, &ty, &st.locals), ctx, "shift count")?.1 } else { ty.clone() };
    let values = wgsl_operands(&[(lhs, &ty), (rhs, &count_ty)], ctx, st, helpers, setup)?;
    let [l, r] = <[String; 2]>::try_from(values).map_err(|_| unsupported(TARGET, "bitwise operands"))?;
    let sym = match op {
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        _ => ">>",
    };
    if shift {
        let count = wgsl_count(&count_ty, &r, ctx, helpers, setup);
        return Ok(format!("({l} {sym} {count})"));
    }
    Ok(format!("({l} {sym} {r})"))
}

/// Bitwise complement `~x` (exact two's complement on both `i32` and `u32`).
// @sace-calls wgsl_int
pub(super) fn emit_wgsl_bit_not(
    inner: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
    helpers: &mut BTreeSet<WgslHelper>,
    setup: &mut WgslSetup,
) -> Result<String, EmitError> {
    let fallback = expected.cloned().unwrap_or_else(|| TypeExpr::named("Int"));
    let (_, ty) = wgsl_int(&ctx.typed_or(inner, &fallback, &st.locals), ctx, "bitwise `~`")?;
    Ok(format!("(~{})", emit_wgsl_expr(inner, Some(&ty), ctx, st, helpers, setup)?))
}

/// `array<T, N>(e0, …)` typed by the expected type or the literal itself.
// @sace-calls wgsl_operands
pub(super) fn emit_wgsl_array_lit(
    lit: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
    helpers: &mut BTreeSet<WgslHelper>,
    setup: &mut WgslSetup,
) -> Result<String, EmitError> {
    let Expr::ArrayLit { elements, .. } = lit else { return Err(unsupported(TARGET, "array literal")) };
    let ty = expected
        .filter(|t| ctx.array_parts(t).is_some())
        .cloned()
        .or_else(|| ctx.infer_expr_type(lit, &st.locals))
        .ok_or_else(|| unsupported(TARGET, "untyped array literal"))?;
    let (elem, size) = ctx.array_parts(&ty).ok_or_else(|| unsupported(TARGET, "array literal type"))?;
    if size != elements.len() {
        return Err(unsupported(TARGET, format!("array literal of {} elements for `{ty}`", elements.len())));
    }
    let items: Vec<(&Expr, &TypeExpr)> = elements.iter().map(|e| (e, &elem)).collect();
    let values = wgsl_operands(&items, ctx, st, helpers, setup)?;
    Ok(format!("{}({})", wgsl_type(&ty, ctx)?, values.join(", ")))
}

/// `arrayGet(a, i)` reads `a[i]`; `arraySet(edit a, i, v)` becomes the statement `a[i] = v`.
/// Constant in-range indices are used directly; others go through `sal_index_*`.
// @sace-calls wgsl_int
// @sace-calls wgsl_operands
// @sace-calls wgsl_use
fn wgsl_array_access(
    (arr, index, value): (&Expr, &Expr, Option<&Expr>),
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
    helpers: &mut BTreeSet<WgslHelper>,
    setup: &mut WgslSetup,
) -> Result<String, EmitError> {
    let arr_ty = ctx.infer_expr_type(arr, &st.locals).ok_or_else(|| unsupported(TARGET, "array access on unknown type"))?;
    let (elem, size) = ctx.array_parts(&arr_ty).ok_or_else(|| unsupported(TARGET, "array access on non-Array"))?;
    let (scalar, index_ty) = wgsl_int(&ctx.typed_or(index, &TypeExpr::named("Int32"), &st.locals), ctx, "array index")?;
    let mut base = emit_wgsl_expr(arr, None, ctx, st, helpers, setup)?;
    let (position, user_calls) = (setup.statements.len(), setup.user_calls);
    let raw = wgsl_operands(&[(index, &index_ty)], ctx, st, helpers, setup)?.into_iter().next().unwrap_or_default();
    let constant = matches!(index, Expr::IntLit(i, _) if (0..size as i128).contains(i));
    let mut slot = match index {
        _ if constant => raw,
        _ => {
            let helper = if scalar == WgslScalar::U32 { WgslP111::IndexU32 } else { WgslP111::IndexI32 };
            wgsl_use(helper, &format!("{raw}, {size}u"), helpers, setup)
        }
    };
    match value {
        Some(v) => {
            // Index, bounds check, then value: the check runs before the value's effects.
            if !constant {
                setup.capture_operand(&mut slot, Some(&TypeExpr::named("UInt32")), setup.statements.len(), ctx, st)?;
            }
            let value = wgsl_operands(&[(v, &elem)], ctx, st, helpers, setup)?.into_iter().next().unwrap_or_default();
            Ok(format!("{base}[{slot}] = {value}"))
        }
        None => {
            if position < setup.statements.len() || setup.user_calls > user_calls {
                setup.capture_operand(&mut base, Some(&arr_ty), position, ctx, st)?;
            }
            Ok(format!("({base}[{slot}])"))
        }
    }
}

/// `rotateLeft` / `rotateRight`, `arrayGet` / `arraySet` / `arrayLength` and `assert` /
/// `assertEq`; `None` for any other callee.
// @sace-calls wgsl_array_access
// @sace-calls wgsl_int
// @sace-calls wgsl_operands
// @sace-calls wgsl_count
// @sace-calls wgsl_use
// @sace-calls rotate_type
pub(super) fn emit_wgsl_p111_call(
    callee: &str,
    args: &[CallArg],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
    helpers: &mut BTreeSet<WgslHelper>,
    setup: &mut WgslSetup,
) -> Option<Result<String, EmitError>> {
    let int = TypeExpr::named("Int");
    let run = || -> Result<String, EmitError> {
        match (callee, args) {
            ("rotateLeft" | "rotateRight", [value, count]) => {
                let (scalar, ty) = wgsl_int(&ctx.rotate_type(&value.expr, expected, &st.locals), ctx, callee)?;
                let count_ty = wgsl_int(&ctx.typed_or(&count.expr, &ty, &st.locals), ctx, "rotate count")?.1;
                let values = wgsl_operands(&[(&value.expr, &ty), (&count.expr, &count_ty)], ctx, st, helpers, setup)?;
                let [v, c] = <[String; 2]>::try_from(values).map_err(|_| unsupported(TARGET, "rotate operands"))?;
                let c = wgsl_count(&count_ty, &c, ctx, helpers, setup);
                let helper = match (callee == "rotateLeft", scalar) {
                    (true, WgslScalar::U32) => WgslP111::RotlU32,
                    (false, WgslScalar::U32) => WgslP111::RotrU32,
                    (true, _) => WgslP111::RotlI32,
                    (false, _) => WgslP111::RotrI32,
                };
                Ok(wgsl_use(helper, &format!("{v}, {c}"), helpers, setup))
            }
            ("arrayLength", [arr]) => {
                let ty = ctx.infer_expr_type(&arr.expr, &st.locals);
                let (_, size) = ty.as_ref().and_then(|t| ctx.array_parts(t)).ok_or_else(|| unsupported(TARGET, "arrayLength on non-Array"))?;
                if arr.expr.place_path().is_none() {
                    // A non-place operand (e.g. a call) is still evaluated for its effects.
                    let value = emit_wgsl_expr(&arr.expr, ty.as_ref(), ctx, st, helpers, setup)?;
                    setup.statements.push_str(&format!("_ = {value};\n"));
                }
                Ok(size.to_string())
            }
            ("arrayGet", [arr, index]) => wgsl_array_access((&arr.expr, &index.expr, None), ctx, st, helpers, setup),
            ("arraySet", [arr, index, value]) => wgsl_array_access((&arr.expr, &index.expr, Some(&value.expr)), ctx, st, helpers, setup),
            ("assert", [cond]) => {
                let c = emit_wgsl_expr(&cond.expr, Some(&TypeExpr::named("Bool")), ctx, st, helpers, setup)?;
                Ok(wgsl_use(WgslP111::Assert, &c, helpers, setup))
            }
            ("assertEq", [first, second]) => {
                let typed = if is_loose(&first.expr) { &second.expr } else { &first.expr };
                let ty = ctx.typed_or(typed, &int, &st.locals);
                let ty = match ctx.resolve_base(&ty) {
                    TypeExpr::Named(n) if n == "Int" => TypeExpr::named("Int32"),
                    TypeExpr::Named(n) if n == "Bool" || wgsl_scalar_of(Some(&ty), ctx).is_some() => ty.clone(),
                    _ => return Err(unsupported(TARGET, "assertEq on non-scalar values")),
                };
                let values = wgsl_operands(&[(&first.expr, &ty), (&second.expr, &ty)], ctx, st, helpers, setup)?;
                Ok(wgsl_use(WgslP111::Assert, &format!("({})", values.join(" == ")), helpers, setup))
            }
            _ => Err(unsupported(TARGET, format!("call to `{callee}` with {} arguments", args.len()))),
        }
    };
    matches!(callee, "rotateLeft" | "rotateRight" | "arrayGet" | "arraySet" | "arrayLength" | "assert" | "assertEq").then(run)
}
