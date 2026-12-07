use super::super::{EmitContext, EmitError, check_call_aliasing, unsupported};
use super::js_runtime::{
    JsNumKind, TARGET, classify_js_num, emit_decimal_int, emit_decimal_lit, int_bounds_args,
    int_width_of, is_composite_ty, is_decimal_ty, is_float32_ty, is_fresh_ctor, is_numeric_ty,
    resolve_expr_type, validate_js_type,
};
use sal_core::ast::{BinOp, CallArg, Expr, Field, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

fn emit_ctor_fields(
    fields: &[Field],
    args: &[CallArg],
    tag: Option<&str>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    let mut parts = Vec::with_capacity(args.len() + usize::from(tag.is_some()));
    if let Some(t) = tag {
        parts.push(format!("tag: {t:?}"));
    }
    for (idx, a) in args.iter().enumerate() {
        let field = match &a.name {
            Some(n) => fields.iter().find(|f| f.name == *n),
            None => fields.get(idx),
        }
        .ok_or_else(|| unsupported(TARGET, format!("constructor field at index {idx}")))?;
        let mut val = emit_js_expr(&a.expr, Some(&field.ty), ctx, locals)?;
        if is_composite_ty(&field.ty, ctx) && !is_fresh_ctor(&a.expr, ctx) {
            val = format!("salClone({val})");
        }
        parts.push(format!("{}: {val}", field.name));
    }
    Ok(format!("{{ {} }}", parts.join(", ")))
}

fn emit_js_call(
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    check_call_aliasing(args, TARGET)?;
    if let Some(rec) = ctx.records.get(callee) {
        return emit_ctor_fields(&rec.fields, args, None, ctx, locals);
    }
    if let Some(choice_name) = ctx.variants.get(callee)
        && let Some(choice) = ctx.choices.get(choice_name)
        && let Some(variant) = choice.variants.iter().find(|v| v.name == callee)
    {
        return emit_ctor_fields(&variant.fields, args, Some(&variant.name), ctx, locals);
    }
    let Some(sig) = ctx.functions.get(callee) else {
        return Err(unsupported(TARGET, format!("call to `{callee}`")));
    };
    let mut rendered = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let expected = sig.params.get(idx).map(|p| &p.ty);
        rendered.push(emit_js_expr(&a.expr, expected, ctx, locals)?);
    }
    Ok(format!("{callee}({})", rendered.join(", ")))
}

fn emit_js_cast(
    expr: &Expr,
    ty: &TypeExpr,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    validate_js_type(ty, ctx)?;
    let dst_base = ctx.resolve_base(ty);
    if is_decimal_ty(dst_base, ctx) {
        match expr {
            Expr::FloatLit(_, raw, _) => return emit_decimal_lit(raw, false),
            Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => {
                if let Expr::FloatLit(_, raw, _) = inner.as_ref() {
                    return emit_decimal_lit(raw, true);
                }
            }
            _ => {}
        }
    }
    if let Some(dw) = int_width_of(dst_base, ctx) {
        let lit = match expr {
            Expr::IntLit(n, _) => Some(*n),
            Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => match inner.as_ref() {
                Expr::IntLit(n, _) => n.checked_neg(),
                _ => None,
            },
            _ => None,
        };
        if let Some(n) = lit {
            return if dw.in_range(n) {
                Ok(format!("{n}n"))
            } else {
                Ok(format!("salCastInt({n}n, {})", int_bounds_args(dw)))
            };
        }
    }
    let src_ty = resolve_expr_type(expr, None, ctx, locals)
        .ok_or_else(|| unsupported(TARGET, format!("cast to `{ty}`")))?;
    let src_base = ctx.resolve_base(&src_ty);
    if src_base == dst_base {
        return emit_js_expr(expr, Some(ty), ctx, locals);
    }
    let inner = emit_js_expr(expr, Some(&src_ty), ctx, locals)?;
    match (classify_js_num(src_base, ctx), classify_js_num(dst_base, ctx)) {
        (Some(JsNumKind::Int(sw)), Some(JsNumKind::Int(dw))) => {
            if sw == dw || IntWidth::can_widen(sw, dw) {
                Ok(inner)
            } else {
                Ok(format!("salCastInt({inner}, {})", int_bounds_args(dw)))
            }
        }
        (Some(JsNumKind::Float(_)), Some(JsNumKind::Int(dw))) => {
            Ok(format!("salFloatToInt({inner}, {})", int_bounds_args(dw)))
        }
        (Some(JsNumKind::Int(_)), Some(JsNumKind::Float(true))) => {
            Ok(format!("Math.fround(Number({inner}))"))
        }
        (Some(JsNumKind::Int(_)), Some(JsNumKind::Float(false))) => Ok(format!("Number({inner})")),
        (Some(JsNumKind::Float(_)), Some(JsNumKind::Float(true))) => {
            Ok(format!("Math.fround({inner})"))
        }
        (Some(JsNumKind::Float(_)), Some(JsNumKind::Float(false))) => Ok(inner),
        (Some(JsNumKind::Int(_)), Some(JsNumKind::Decimal)) => Ok(format!("salDecFromInt({inner})")),
        (Some(JsNumKind::Float(_)), Some(JsNumKind::Decimal)) => {
            Ok(format!("salDecFromFloat({inner})"))
        }
        (Some(JsNumKind::Decimal), Some(JsNumKind::Int(dw))) => {
            Ok(format!("salDecToInt({inner}, {})", int_bounds_args(dw)))
        }
        (Some(JsNumKind::Decimal), Some(JsNumKind::Float(true))) => {
            Ok(format!("Math.fround(salDecToFloat({inner}))"))
        }
        (Some(JsNumKind::Decimal), Some(JsNumKind::Float(false))) => {
            Ok(format!("salDecToFloat({inner})"))
        }
        _ => Err(unsupported(TARGET, format!("cast to `{ty}`"))),
    }
}

fn emit_js_binary(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    if matches!(op, BinOp::And | BinOp::Or) {
        let bool_ty = TypeExpr::named("Bool");
        let l = emit_js_expr(lhs, Some(&bool_ty), ctx, locals)?;
        let r = emit_js_expr(rhs, Some(&bool_ty), ctx, locals)?;
        return Ok(format!("({l} {} {r})", if op == BinOp::And { "&&" } else { "||" }));
    }
    let op_ty = if !lhs.is_untyped_numeric() {
        resolve_expr_type(lhs, expected, ctx, locals)
    } else if !rhs.is_untyped_numeric() {
        resolve_expr_type(rhs, expected, ctx, locals)
    } else {
        expected
            .filter(|t| is_numeric_ty(t, ctx))
            .cloned()
            .or_else(|| resolve_expr_type(lhs, expected, ctx, locals))
    };
    let l = emit_js_expr(lhs, op_ty.as_ref(), ctx, locals)?;
    let r = emit_js_expr(rhs, op_ty.as_ref(), ctx, locals)?;
    if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) {
        if let Some(w) = op_ty.as_ref().and_then(|t| int_width_of(t, ctx)) {
            let helper = match op {
                BinOp::Add => "salAdd",
                BinOp::Sub => "salSub",
                BinOp::Mul => "salMul",
                BinOp::Div => "salDiv",
                BinOp::Rem => "salRem",
                _ => return Err(unsupported(TARGET, format!("operator `{op}`"))),
            };
            return Ok(format!("{helper}({l}, {r}, {})", int_bounds_args(w)));
        }
        if op_ty.as_ref().is_some_and(|t| is_decimal_ty(t, ctx)) {
            let helper = match op {
                BinOp::Add => "salDecAdd",
                BinOp::Sub => "salDecSub",
                BinOp::Mul => "salDecMul",
                _ => return Err(unsupported(TARGET, format!("Decimal `{op}`"))),
            };
            return Ok(format!("{helper}({l}, {r})"));
        }
        if op_ty.as_ref().is_some_and(|t| is_float32_ty(t, ctx)) {
            return Ok(format!("Math.fround(({l}) {op} ({r}))"));
        }
        return Ok(format!("(({l}) {op} ({r}))"));
    }
    if op_ty.as_ref().is_some_and(|t| is_decimal_ty(t, ctx)) {
        let cmp = match op {
            BinOp::Eq => "=== 0",
            BinOp::Ne => "!== 0",
            BinOp::Lt => "< 0",
            BinOp::Le => "<= 0",
            BinOp::Gt => "> 0",
            BinOp::Ge => ">= 0",
            _ => return Err(unsupported(TARGET, format!("operator `{op}`"))),
        };
        return Ok(format!("(salDecCmp({l}, {r}) {cmp})"));
    }
    if matches!(op, BinOp::Eq | BinOp::Ne)
        && op_ty.as_ref().is_some_and(|t| is_composite_ty(t, ctx))
    {
        return Ok(if op == BinOp::Eq {
            format!("salEq({l}, {r})")
        } else {
            format!("(!salEq({l}, {r}))")
        });
    }
    let sym = match op {
        BinOp::Eq => "===",
        BinOp::Ne => "!==",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        _ => return Err(unsupported(TARGET, format!("operator `{op}`"))),
    };
    Ok(format!("({l} {sym} {r})"))
}

fn emit_js_neg(
    inner: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    if let Expr::IntLit(n, _) = inner {
        let neg = n
            .checked_neg()
            .ok_or_else(|| unsupported(TARGET, format!("integer literal `-{n}` overflow")))?;
        if expected.is_some_and(|t| is_decimal_ty(t, ctx)) {
            return emit_decimal_int(neg);
        }
        if !(i128::from(i64::MIN)..=i128::from(u64::MAX)).contains(&neg) {
            return Err(unsupported(TARGET, format!("integer literal `{neg}` out of 64-bit range")));
        }
        return Ok(format!("{neg}n"));
    }
    if let Expr::FloatLit(v, raw, _) = inner {
        if expected.is_some_and(|t| is_decimal_ty(t, ctx)) {
            return emit_decimal_lit(raw, true);
        }
        if !v.is_finite() {
            return Err(unsupported(TARGET, "non-finite float literal"));
        }
        return Ok(if expected.is_some_and(|t| is_float32_ty(t, ctx)) {
            format!("Math.fround(-({raw}))")
        } else {
            format!("-({raw})")
        });
    }
    let ty = resolve_expr_type(inner, expected, ctx, locals);
    let val = emit_js_expr(inner, ty.as_ref(), ctx, locals)?;
    if let Some(w) = ty.as_ref().and_then(|t| int_width_of(t, ctx)) {
        return Ok(format!("salNeg({val}, {})", int_bounds_args(w)));
    }
    if ty.as_ref().is_some_and(|t| is_decimal_ty(t, ctx)) {
        return Ok(format!("salDecNeg({val})"));
    }
    if ty.as_ref().is_some_and(|t| is_float32_ty(t, ctx)) {
        return Ok(format!("Math.fround(-({val}))"));
    }
    Ok(format!("-({val})"))
}

pub fn emit_js_expr(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    match expr {
        Expr::IntLit(n, _) => {
            if expected.is_some_and(|t| is_decimal_ty(t, ctx)) {
                return emit_decimal_int(*n);
            }
            if !(i128::from(i64::MIN)..=i128::from(u64::MAX)).contains(n) {
                return Err(unsupported(TARGET, format!("integer literal `{n}` out of 64-bit range")));
            }
            Ok(format!("{n}n"))
        }
        Expr::FloatLit(v, raw, _) => {
            if expected.is_some_and(|t| is_decimal_ty(t, ctx)) {
                return emit_decimal_lit(raw, false);
            }
            if !v.is_finite() {
                return Err(unsupported(TARGET, "non-finite float literal"));
            }
            Ok(if expected.is_some_and(|t| is_float32_ty(t, ctx)) {
                format!("Math.fround({raw})")
            } else {
                raw.clone()
            })
        }
        Expr::BoolLit(b, _) => Ok(b.to_string()),
        Expr::StrLit(s, _) => Ok(format!("{s:?}")),
        Expr::Var(v, _) => {
            if v == "Unit" {
                return Ok("undefined".to_string());
            }
            if !locals.contains_key(v)
                && let Some(choice) = ctx.variants.get(v)
            {
                return Ok(format!("{choice}.{v}"));
            }
            Ok(v.clone())
        }
        Expr::UnitWrap { expr, unit, .. } => {
            let base = ctx
                .units
                .get(unit)
                .ok_or_else(|| unsupported(TARGET, format!("unknown unit `{unit}`")))?;
            validate_js_type(base, ctx)?;
            emit_js_expr(expr, Some(base), ctx, locals)
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
        Expr::Cast { expr, ty, .. } => emit_js_cast(expr, ty, ctx, locals),
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => emit_js_neg(expr, expected, ctx, locals),
        Expr::Unary { op: UnaryOp::Not, expr, .. } => {
            let b = TypeExpr::named("Bool");
            Ok(format!("!({})", emit_js_expr(expr, Some(&b), ctx, locals)?))
        }
        Expr::Binary { op, lhs, rhs, .. } => emit_js_binary(*op, lhs, rhs, expected, ctx, locals),
        Expr::FieldAccess { base, field, .. } => {
            Ok(format!("{}.{field}", emit_js_expr(base, None, ctx, locals)?))
        }
        Expr::Call { callee, args, .. } => emit_js_call(callee, args, ctx, locals),
        Expr::MethodCall { method, .. } => Err(unsupported(TARGET, format!("method call `.{method}(...)`"))),
    }
}
