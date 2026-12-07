use super::rust_ops::{emit_rs_call, emit_rs_cast, rs_decimal_lit, rs_int_lit_typed};
use super::rust_runtime::{RsUses, rs_int_info};
use super::super::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, Expr, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;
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

pub fn rs_needs_clone(ty: &TypeExpr, ctx: &EmitContext) -> bool {
    matches!(
        ctx.resolve_base(ty),
        TypeExpr::Named(n)
            if n == "String"
                || n == "Bytes"
                || ctx.records.contains_key(n)
                || ctx.choices.contains_key(n)
    )
}

pub fn rs_resolve_expr_ty(
    expr: &Expr,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Option<TypeExpr> {
    if let Expr::Call { callee, .. } = expr {
        let builtin = match callee.as_str() {
            "decimalFromInt" | "decimalFromScaled" | "decimalAdd" | "decimalSub"
            | "decimalMul" => Some("Decimal"),
            "decimalEquals" | "decimalLessThan" => Some("Bool"),
            "decimalMantissa" | "decimalScale" => Some("Int"),
            _ => None,
        };
        if let Some(name) = builtin {
            return Some(TypeExpr::named(name));
        }
    }
    if let Expr::Binary { op, lhs, rhs, .. } = expr {
        return match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let chosen = if lhs.is_untyped_numeric() && !rhs.is_untyped_numeric() {
                    rhs
                } else {
                    lhs
                };
                rs_resolve_expr_ty(chosen, ctx, locals)
            }
            _ => Some(TypeExpr::named("Bool")),
        };
    }
    if let Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } = expr {
        return rs_resolve_expr_ty(inner, ctx, locals);
    }
    ctx.infer_expr_type(expr, locals)
}

fn rs_width_and_dec(ty: Option<&TypeExpr>, ctx: &EmitContext) -> (Option<IntWidth>, bool) {
    match ty.map(|t| ctx.resolve_base(t)) {
        Some(TypeExpr::Named(n)) if n == "Decimal" => (None, true),
        Some(TypeExpr::Named(n)) => (IntWidth::from_type_name(n), false),
        _ => (None, false),
    }
}

fn rs_float_lit(raw: &str, expected: Option<&TypeExpr>, ctx: &EmitContext) -> String {
    let is_f32 =
        expected.is_some_and(|t| matches!(ctx.resolve_base(t), TypeExpr::Named(n) if n == "Float32"));
    if is_f32 {
        if raw.contains('.') || raw.contains('e') || raw.contains('E') {
            format!("{raw}_f32")
        } else {
            format!("{raw}.0_f32")
        }
    } else {
        raw.to_string()
    }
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
    let op_ty = if !lhs.is_untyped_numeric() {
        rs_resolve_expr_ty(lhs, ctx, &st.locals)
    } else if !rhs.is_untyped_numeric() {
        rs_resolve_expr_ty(rhs, ctx, &st.locals)
    } else if is_arith {
        expected.cloned().or_else(|| rs_resolve_expr_ty(lhs, ctx, &st.locals))
    } else {
        rs_resolve_expr_ty(lhs, ctx, &st.locals)
    };
    let l = emit_rs_expr(lhs, op_ty.as_ref(), ctx, st, uses)?;
    let r = emit_rs_expr(rhs, op_ty.as_ref(), ctx, st, uses)?;
    let (int_w, is_dec) = rs_width_and_dec(op_ty.as_ref(), ctx);
    if is_dec {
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
        && let Some(w) = int_w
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
    let (exp_w, exp_dec) = rs_width_and_dec(expected, ctx);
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
            Ok(rs_float_lit(raw, expected, ctx))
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
                return Ok(format!("-({})", rs_float_lit(raw, expected, ctx)));
            }
            let val_ty = rs_resolve_expr_ty(expr, ctx, &st.locals).or_else(|| expected.cloned());
            let inner = emit_rs_expr(expr, val_ty.as_ref(), ctx, st, uses)?;
            let (vw, vdec) = rs_width_and_dec(val_ty.as_ref(), ctx);
            if vdec {
                uses.uses_decimal = true;
                return Ok(format!("({inner}).neg()"));
            }
            if let Some(w) = vw && w.is_signed() {
                uses.arith_widths.insert(w);
                let (rt, _) = rs_int_info(w);
                return Ok(format!("sal_neg_{rt}({inner})"));
            }
            Ok(format!("-({inner})"))
        }
        Expr::Binary { op, lhs, rhs, .. } => emit_rs_binary(*op, lhs, rhs, expected, ctx, st, uses),
        Expr::FieldAccess { base, field, .. } => {
            let place = format!("{}.{field}", emit_rs_place(base, ctx, st, uses)?);
            let clone_it = rs_resolve_expr_ty(expr, ctx, &st.locals)
                .is_some_and(|t| rs_needs_clone(&t, ctx));
            Ok(if clone_it { format!("({place}).clone()") } else { place })
        }
        Expr::Call { callee, args, .. } => emit_rs_call(callee, args, ctx, st, uses),
        Expr::MethodCall { method, .. } => {
            Err(unsupported(TARGET, format!("method call `.{method}(...)`")))
        }
    }
}
