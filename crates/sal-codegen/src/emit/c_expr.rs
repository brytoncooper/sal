use super::c_ops::{c_decimal_lit, c_int_lit_typed, emit_c_call, emit_c_cast};
use super::c_runtime::{CUses, c_width_suffix};
use super::super::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, ChoiceDecl, Expr, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

pub const TARGET: &str = "c";

pub struct CFnState<'a> {
    pub record_ptrs: BTreeSet<&'a str>,
    pub scalar_ptrs: BTreeSet<&'a str>,
    pub locals: BTreeMap<String, TypeExpr>,
    pub ret_ty: &'a TypeExpr,
    pub tmp_counter: usize,
}

pub fn c_choice_has_payload(ch: &ChoiceDecl) -> bool {
    ch.variants.iter().any(|v| !v.fields.is_empty())
}

pub fn c_type(ty: &TypeExpr, ctx: &EmitContext, uses: &mut CUses) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Int64" => Ok("int64_t".to_string()),
            "Int32" => Ok("int32_t".to_string()),
            "Int16" => Ok("int16_t".to_string()),
            "Int8" => Ok("int8_t".to_string()),
            "UInt64" => Ok("uint64_t".to_string()),
            "UInt32" => Ok("uint32_t".to_string()),
            "UInt16" => Ok("uint16_t".to_string()),
            "UInt8" => Ok("uint8_t".to_string()),
            "Float" | "Float64" => Ok("double".to_string()),
            "Float32" => Ok("float".to_string()),
            "Bool" => Ok("bool".to_string()),
            "Unit" => Ok("void".to_string()),
            "String" => Ok("const char*".to_string()),
            "Decimal" => {
                uses.uses_decimal = true;
                Ok("SalDecimal".to_string())
            }
            "Bytes" => Err(unsupported(TARGET, "Bytes")),
            other if ctx.records.contains_key(other) || ctx.choices.contains_key(other) => {
                Ok(other.to_string())
            }
            other => Err(unsupported(TARGET, format!("type `{other}`"))),
        },
        TypeExpr::Generic { name, .. } => Err(unsupported(TARGET, format!("generic type `{name}`"))),
        TypeExpr::Array { .. } => Err(unsupported(TARGET, "Array value type")),
    }
}

pub fn c_decl(
    ty: &TypeExpr,
    name: &str,
    ctx: &EmitContext,
    uses: &mut CUses,
) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Array { elem, size } => {
            if *size == 0 {
                return Err(unsupported(TARGET, "zero-length Array"));
            }
            c_decl(elem, &format!("{name}[{size}]"), ctx, uses)
        }
        _ => Ok(format!("{} {name}", c_type(ty, ctx, uses)?)),
    }
}

pub fn c_infer_type(
    expr: &Expr,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Option<TypeExpr> {
    match expr {
        Expr::Call { callee, .. } => match callee.as_str() {
            "decimalFromInt" | "decimalFromScaled" | "decimalAdd" | "decimalSub"
            | "decimalMul" => Some(TypeExpr::named("Decimal")),
            "decimalEquals" | "decimalLessThan" => Some(TypeExpr::named("Bool")),
            "decimalMantissa" | "decimalScale" => Some(TypeExpr::named("Int")),
            _ => ctx.infer_expr_type(expr, locals),
        },
        Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => c_infer_type(inner, ctx, locals),
        Expr::Binary { op, lhs, rhs, .. } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                if lhs.is_untyped_numeric() && !rhs.is_untyped_numeric() {
                    c_infer_type(rhs, ctx, locals)
                } else {
                    c_infer_type(lhs, ctx, locals)
                }
            }
            _ => Some(TypeExpr::named("Bool")),
        },
        _ => ctx.infer_expr_type(expr, locals),
    }
}

fn c_is_decimal(ty: Option<&TypeExpr>, ctx: &EmitContext) -> bool {
    ty.is_some_and(|t| matches!(ctx.resolve_base(t), TypeExpr::Named(n) if n == "Decimal"))
}

pub fn c_int_width_of(ty: Option<&TypeExpr>, ctx: &EmitContext) -> Option<IntWidth> {
    match ctx.resolve_base(ty?) {
        TypeExpr::Named(n) => IntWidth::from_type_name(n),
        _ => None,
    }
}

fn c_float_lit(raw: &str, expected: Option<&TypeExpr>, ctx: &EmitContext) -> String {
    let is_f32 =
        expected.is_some_and(|t| matches!(ctx.resolve_base(t), TypeExpr::Named(n) if n == "Float32"));
    if is_f32 {
        if raw.contains('.') || raw.contains('e') || raw.contains('E') {
            format!("{raw}f")
        } else {
            format!("{raw}.0f")
        }
    } else {
        raw.to_string()
    }
}

fn emit_c_binary(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &CFnState<'_>,
    uses: &mut CUses,
) -> Result<String, EmitError> {
    if matches!(op, BinOp::And | BinOp::Or) {
        let bt = TypeExpr::named("Bool");
        let l = emit_c_expr(lhs, Some(&bt), ctx, st, uses)?;
        let r = emit_c_expr(rhs, Some(&bt), ctx, st, uses)?;
        let op_s = if op == BinOp::And { "&&" } else { "||" };
        return Ok(format!("({l} {op_s} {r})"));
    }
    let is_arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
    let op_ty = if !lhs.is_untyped_numeric() {
        c_infer_type(lhs, ctx, &st.locals)
    } else if !rhs.is_untyped_numeric() {
        c_infer_type(rhs, ctx, &st.locals)
    } else if is_arith {
        expected.cloned().or_else(|| c_infer_type(lhs, ctx, &st.locals))
    } else {
        c_infer_type(lhs, ctx, &st.locals)
    };
    if matches!(op, BinOp::Eq | BinOp::Ne)
        && op_ty.as_ref().is_some_and(|t| ctx.resolve_base(t) == &TypeExpr::named("String"))
    {
        return Err(unsupported(TARGET, "String equality comparison"));
    }
    let l = emit_c_expr(lhs, op_ty.as_ref(), ctx, st, uses)?;
    let r = emit_c_expr(rhs, op_ty.as_ref(), ctx, st, uses)?;
    if c_is_decimal(op_ty.as_ref(), ctx) {
        uses.uses_decimal = true;
        return match op {
            BinOp::Add => Ok(format!("sal_dec_add({l}, {r})")),
            BinOp::Sub => Ok(format!("sal_dec_sub({l}, {r})")),
            BinOp::Mul => Ok(format!("sal_dec_mul({l}, {r})")),
            BinOp::Div | BinOp::Rem => Err(unsupported(TARGET, format!("Decimal `{op}`"))),
            BinOp::Eq => Ok(format!("sal_dec_eq({l}, {r})")),
            BinOp::Ne => Ok(format!("(!sal_dec_eq({l}, {r}))")),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                Ok(format!("(sal_dec_cmp({l}, {r}) {op} 0)"))
            }
            _ => Err(unsupported(TARGET, format!("Decimal `{op}`"))),
        };
    }
    if is_arith
        && let Some(w) = c_int_width_of(op_ty.as_ref(), ctx)
    {
        uses.arith_widths.insert(w);
        let tag = match op {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::Mul => "mul",
            BinOp::Div => "div",
            _ => "rem",
        };
        return Ok(format!("sal_{tag}_{}({l}, {r})", c_width_suffix(w)));
    }
    Ok(format!("({l} {op} {r})"))
}

pub fn emit_c_expr(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &CFnState<'_>,
    uses: &mut CUses,
) -> Result<String, EmitError> {
    match expr {
        Expr::IntLit(n, _) => {
            if c_is_decimal(expected, ctx) {
                return c_decimal_lit(&n.to_string(), false, uses);
            }
            c_int_lit_typed(*n, c_int_width_of(expected, ctx))
        }
        Expr::FloatLit(v, raw, _) => {
            if !v.is_finite() {
                return Err(unsupported(TARGET, "non-finite float literal"));
            }
            if c_is_decimal(expected, ctx) {
                return c_decimal_lit(raw, false, uses);
            }
            Ok(c_float_lit(raw, expected, ctx))
        }
        Expr::BoolLit(b, _) => Ok(b.to_string()),
        Expr::StrLit(s, _) => Ok(format!("{s:?}")),
        Expr::Var(v, _) => {
            if !st.locals.contains_key(v)
                && let Some(choice) = ctx.variants.get(v)
                && let Some(ch) = ctx.choices.get(choice)
            {
                return Ok(if c_choice_has_payload(ch) {
                    format!("({choice}){{ .tag = {choice}_TAG_{v} }}")
                } else {
                    format!("{choice}_{v}")
                });
            }
            if st.scalar_ptrs.contains(v.as_str()) || st.record_ptrs.contains(v.as_str()) {
                return Ok(format!("(*{v})"));
            }
            Ok(v.clone())
        }
        Expr::UnitWrap { expr, unit, .. } => {
            let base = ctx
                .units
                .get(unit)
                .ok_or_else(|| unsupported(TARGET, format!("unknown unit `{unit}`")))?;
            let _ = c_type(base, ctx, uses)?;
            emit_c_expr(expr, Some(base), ctx, st, uses)
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
        Expr::Cast { expr, ty, .. } => emit_c_cast(expr, ty, ctx, st, uses),
        Expr::Unary { op: UnaryOp::Not, expr, .. } => {
            let bt = TypeExpr::named("Bool");
            Ok(format!("!({})", emit_c_expr(expr, Some(&bt), ctx, st, uses)?))
        }
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => {
            if let Expr::IntLit(n, _) = expr.as_ref() {
                let neg = n.checked_neg().ok_or_else(|| unsupported(TARGET, "int literal overflow"))?;
                if c_is_decimal(expected, ctx) {
                    return c_decimal_lit(&n.to_string(), true, uses);
                }
                return c_int_lit_typed(neg, c_int_width_of(expected, ctx));
            }
            if let Expr::FloatLit(v, raw, _) = expr.as_ref() {
                if !v.is_finite() {
                    return Err(unsupported(TARGET, "non-finite float literal"));
                }
                if c_is_decimal(expected, ctx) {
                    return c_decimal_lit(raw, true, uses);
                }
                return Ok(format!("-({})", c_float_lit(raw, expected, ctx)));
            }
            let val_ty = c_infer_type(expr, ctx, &st.locals).or_else(|| expected.cloned());
            let inner = emit_c_expr(expr, val_ty.as_ref(), ctx, st, uses)?;
            if c_is_decimal(val_ty.as_ref(), ctx) {
                uses.uses_decimal = true;
                return Ok(format!("sal_dec_neg({inner})"));
            }
            if let Some(w) = c_int_width_of(val_ty.as_ref(), ctx) && w.is_signed() {
                uses.arith_widths.insert(w);
                return Ok(format!("sal_neg_{}({inner})", c_width_suffix(w)));
            }
            Ok(format!("-({inner})"))
        }
        Expr::Binary { op, lhs, rhs, .. } => emit_c_binary(*op, lhs, rhs, expected, ctx, st, uses),
        Expr::FieldAccess { base, field, .. } => {
            if let Expr::Var(v, _) = base.as_ref() && st.record_ptrs.contains(v.as_str()) {
                return Ok(format!("{v}->{field}"));
            }
            Ok(format!("{}.{field}", emit_c_expr(base, None, ctx, st, uses)?))
        }
        Expr::Call { callee, args, .. } => emit_c_call(callee, args, ctx, st, uses),
        Expr::MethodCall { method, .. } => {
            Err(unsupported(TARGET, format!("method call `.{method}(...)`")))
        }
    }
}
