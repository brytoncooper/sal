use super::rust_ops::{emit_rs_call, emit_rs_cast, rs_decimal_lit, rs_int_lit_typed};
use super::rust_runtime::{RsUses, rs_int_info};
use super::super::{EmitContext, EmitError, format_f32_lit, unsupported};
use sal_core::ast::{BinOp, Expr, TypeExpr, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

pub const TARGET: &str = "rust";

pub struct RsFnState<'a> {
    pub scalar_muts: BTreeSet<&'a str>,
    pub ref_records: BTreeSet<&'a str>,
    pub locals: BTreeMap<String, TypeExpr>,
    pub ret_ty: &'a TypeExpr,
}

pub fn rs_type(ty: &TypeExpr, ctx: &EmitContext, uses: &mut RsUses) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Int64" => Ok("i64".to_string()),
            "Int32" => Ok("i32".to_string()),
            "Int16" => Ok("i16".to_string()),
            "Int8" => Ok("i8".to_string()),
            "UInt64" => Ok("u64".to_string()),
            "UInt32" => Ok("u32".to_string()),
            "UInt16" => Ok("u16".to_string()),
            "UInt8" => Ok("u8".to_string()),
            "Float" | "Float64" => Ok("f64".to_string()),
            "Float32" => Ok("f32".to_string()),
            "Bytes" => Ok("Vec<u8>".to_string()),
            "Bool" => Ok("bool".to_string()),
            "Unit" => Ok("()".to_string()),
            "String" => Ok("String".to_string()),
            "Decimal" => {
                uses.uses_decimal = true;
                Ok("SalDecimal".to_string())
            }
            other if ctx.records.contains_key(other) || ctx.choices.contains_key(other) => {
                Ok(other.to_string())
            }
            other => Err(unsupported(TARGET, format!("type `{other}`"))),
        },
        TypeExpr::Generic { name, .. } => Err(unsupported(TARGET, format!("generic type `{name}`"))),
        TypeExpr::Array { elem, size } => {
            if *size == 0 {
                return Err(unsupported(TARGET, "zero-length Array"));
            }
            Ok(format!("[{}; {size}]", rs_type(elem, ctx, uses)?))
        }
    }
}

fn rs_needs_clone(ty: &TypeExpr, ctx: &EmitContext) -> bool {
    matches!(
        ctx.resolve_base(ty),
        TypeExpr::Named(n)
            if n == "String"
                || n == "Bytes"
                || ctx.records.contains_key(n)
                || ctx.choices.contains_key(n)
    )
}

pub fn emit_rs_place(
    expr: &Expr,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    match expr {
        Expr::Var(v, _) => {
            if st.scalar_muts.contains(v.as_str()) {
                Ok(format!("(*{v})"))
            } else {
                Ok(v.clone())
            }
        }
        Expr::FieldAccess { base, field, .. } => {
            Ok(format!("{}.{field}", emit_rs_place(base, ctx, st, uses)?))
        }
        _ => emit_rs_expr(expr, None, ctx, st, uses),
    }
}

fn emit_rs_binary(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    if matches!(op, BinOp::And | BinOp::Or) {
        let bt = TypeExpr::named("Bool");
        let l = emit_rs_expr(lhs, Some(&bt), ctx, st, uses)?;
        let r = emit_rs_expr(rhs, Some(&bt), ctx, st, uses)?;
        let op_s = if op == BinOp::And { "&&" } else { "||" };
        return Ok(format!("({l} {op_s} {r})"));
    }
    let is_arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
    let op_ty = ctx.binary_operand_type(op, lhs, rhs, expected, &st.locals);
    let l = emit_rs_expr(lhs, op_ty.as_ref(), ctx, st, uses)?;
    let r = emit_rs_expr(rhs, op_ty.as_ref(), ctx, st, uses)?;
    if op_ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) {
        uses.uses_decimal = true;
        return match op {
            BinOp::Add => Ok(format!("({l}).add({r})")),
            BinOp::Sub => Ok(format!("({l}).sub({r})")),
            BinOp::Mul => Ok(format!("({l}).mul({r})")),
            BinOp::Div | BinOp::Rem => Err(unsupported(TARGET, format!("Decimal `{op}`"))),
            _ => Ok(format!("({l} {op} {r})")),
        };
    }
    if is_arith
        && let Some(w) = op_ty.as_ref().and_then(|t| ctx.int_width(t))
    {
        uses.arith_widths.insert(w);
        let (rt, _) = rs_int_info(w);
        let tag = match op {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::Mul => "mul",
            BinOp::Div => "div",
            _ => "rem",
        };
        return Ok(format!("sal_{tag}_{rt}({l}, {r})"));
    }
    Ok(format!("({l} {op} {r})"))
}

pub fn emit_rs_expr(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    let exp_dec = expected.is_some_and(|t| ctx.is_decimal(t));
    let exp_w = expected.and_then(|t| ctx.int_width(t));
    match expr {
        Expr::IntLit(n, _) => {
            if exp_dec {
                return rs_decimal_lit(&n.to_string(), false, uses);
            }
            rs_int_lit_typed(*n, exp_w)
        }
        Expr::FloatLit(v, raw, _) => {
            if !v.is_finite() {
                return Err(unsupported(TARGET, "non-finite float literal"));
            }
            if exp_dec {
                return rs_decimal_lit(raw, false, uses);
            }
            if expected.is_some_and(|t| ctx.is_float32(t)) {
                Ok(format_f32_lit(raw, "_f32"))
            } else {
                Ok(raw.to_string())
            }
        }
        Expr::BoolLit(b, _) => Ok(b.to_string()),
        Expr::StrLit(s, _) => Ok(format!("{s:?}.to_string()")),
        Expr::Var(v, _) => {
            if !st.locals.contains_key(v) && let Some(choice) = ctx.variants.get(v) {
                return Ok(format!("{choice}::{v}"));
            }
            let clone_it = st.ref_records.contains(v.as_str())
                || st.locals.get(v).is_some_and(|t| rs_needs_clone(t, ctx));
            if st.scalar_muts.contains(v.as_str()) {
                return Ok(if clone_it { format!("(*{v}).clone()") } else { format!("(*{v})") });
            }
            Ok(if clone_it { format!("({v}).clone()") } else { v.clone() })
        }
        Expr::UnitWrap { expr, unit, .. } => {
            let base = ctx
                .units
                .get(unit)
                .ok_or_else(|| unsupported(TARGET, format!("unknown unit `{unit}`")))?;
            let _ = rs_type(base, ctx, uses)?;
            emit_rs_expr(expr, Some(base), ctx, st, uses)
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
        Expr::Cast { expr, ty, .. } => emit_rs_cast(expr, ty, ctx, st, uses),
        Expr::Unary { op: UnaryOp::Not, expr, .. } => {
            let bt = TypeExpr::named("Bool");
            Ok(format!("!({})", emit_rs_expr(expr, Some(&bt), ctx, st, uses)?))
        }
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => {
            if let Expr::IntLit(n, _) = expr.as_ref() {
                let neg = n.checked_neg().ok_or_else(|| unsupported(TARGET, "int literal overflow"))?;
                if exp_dec {
                    return rs_decimal_lit(&n.to_string(), true, uses);
                }
                return rs_int_lit_typed(neg, exp_w);
            }
            if let Expr::FloatLit(v, raw, _) = expr.as_ref() {
                if !v.is_finite() {
                    return Err(unsupported(TARGET, "non-finite float literal"));
                }
                if exp_dec {
                    return rs_decimal_lit(raw, true, uses);
                }
                let lit = if expected.is_some_and(|t| ctx.is_float32(t)) {
                    format_f32_lit(raw, "_f32")
                } else {
                    raw.to_string()
                };
                return Ok(format!("-({lit})"));
            }
            let val_ty = ctx.infer_expr_type(expr, &st.locals).or_else(|| expected.cloned());
            let inner = emit_rs_expr(expr, val_ty.as_ref(), ctx, st, uses)?;
            if val_ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) {
                uses.uses_decimal = true;
                return Ok(format!("({inner}).neg()"));
            }
            if let Some(w) = val_ty.as_ref().and_then(|t| ctx.int_width(t))
                && w.is_signed()
            {
                uses.arith_widths.insert(w);
                let (rt, _) = rs_int_info(w);
                return Ok(format!("sal_neg_{rt}({inner})"));
            }
            Ok(format!("-({inner})"))
        }
        Expr::Binary { op, lhs, rhs, .. } => emit_rs_binary(*op, lhs, rhs, expected, ctx, st, uses),
        Expr::FieldAccess { base, field, .. } => {
            let place = format!("{}.{field}", emit_rs_place(base, ctx, st, uses)?);
            let clone_it = ctx
                .infer_expr_type(expr, &st.locals)
                .is_some_and(|t| rs_needs_clone(&t, ctx));
            Ok(if clone_it { format!("({place}).clone()") } else { place })
        }
        Expr::Call { callee, args, .. } => emit_rs_call(callee, args, ctx, st, uses),
        Expr::MethodCall { method, .. } => {
            Err(unsupported(TARGET, format!("method call `.{method}(...)`")))
        }
    }
}
