use super::super::{EmitContext, EmitError, check_call_aliasing, unsupported};
use super::st_checked::{
    StHelper, StModuleTracker, TARGET, st_helper_name, st_int_width, st_min_lit,
};
use sal_core::ast::{BinOp, CallArg, Expr, Field, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

pub fn st_type(ty: &TypeExpr, ctx: &EmitContext) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Int64" => Ok("LINT".to_string()),
            "Int32" => Ok("DINT".to_string()),
            "Int16" => Ok("INT".to_string()),
            "Int8" => Ok("SINT".to_string()),
            "UInt64" => Ok("ULINT".to_string()),
            "UInt32" => Ok("UDINT".to_string()),
            "UInt16" => Ok("UINT".to_string()),
            "UInt8" => Ok("USINT".to_string()),
            "Float" | "Float64" => Ok("LREAL".to_string()),
            "Float32" => Ok("REAL".to_string()),
            "Bool" => Ok("BOOL".to_string()),
            "Decimal" => Err(unsupported(TARGET, "Decimal")),
            "Bytes" => Err(unsupported(TARGET, "Bytes")),
            "String" => Err(unsupported(TARGET, "String")),
            "Unit" => Err(unsupported(TARGET, "Unit value type")),
            other if ctx.records.contains_key(other) || ctx.choices.contains_key(other) => {
                Ok(other.to_string())
            }
            other => Err(unsupported(TARGET, format!("type `{other}`"))),
        },
        TypeExpr::Array { elem, size } => {
            if *size == 0 {
                return Err(unsupported(TARGET, "zero-length Array"));
            }
            Ok(format!(
                "ARRAY[0..{}] OF {}",
                size - 1,
                st_type(elem, ctx)?
            ))
        }
        TypeExpr::Generic { name, .. } => {
            Err(unsupported(TARGET, format!("generic type `{name}`")))
        }
    }
}

pub fn st_int_of(ty: &TypeExpr, ctx: &EmitContext) -> Option<IntWidth> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => IntWidth::from_type_name(n),
        _ => None,
    }
}

fn st_float_kind(ty: &TypeExpr, ctx: &EmitContext) -> Option<bool> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) if n == "Float32" => Some(true),
        TypeExpr::Named(n) if matches!(n.as_str(), "Float" | "Float64") => Some(false),
        _ => None,
    }
}

pub fn st_infer_ty(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Option<TypeExpr> {
    if expr.is_untyped_numeric()
        && let Some(exp) = expected
        && (st_int_of(exp, ctx).is_some() || st_float_kind(exp, ctx).is_some())
    {
        return Some(exp.clone());
    }
    match expr {
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem,
            lhs,
            rhs,
            ..
        } => {
            if !lhs.is_untyped_numeric() {
                st_infer_ty(lhs, expected, ctx, locals)
            } else if !rhs.is_untyped_numeric() {
                st_infer_ty(rhs, expected, ctx, locals)
            } else {
                expected.cloned().or_else(|| ctx.infer_expr_type(expr, locals))
            }
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
            ..
        } => st_infer_ty(inner, expected, ctx, locals),
        _ => ctx.infer_expr_type(expr, locals),
    }
}

pub fn st_resolve_ctor_field<'a>(
    fields: &'a [Field],
    arg: &CallArg,
    idx: usize,
) -> Result<&'a Field, EmitError> {
    match &arg.name {
        Some(n) => fields.iter().find(|f| f.name == *n),
        None => fields.get(idx),
    }
    .ok_or_else(|| unsupported(TARGET, format!("record field at index {idx}")))
}

fn emit_st_cast(
    expr: &Expr,
    ty: &TypeExpr,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
    trk: &mut StModuleTracker,
) -> Result<String, EmitError> {
    let _ = st_type(ty, ctx)?;
    let dst_base = ctx.resolve_base(ty);
    if let Some(dw) = st_int_of(dst_base, ctx) {
        let lit = match expr {
            Expr::IntLit(n, _) => Some(*n),
            Expr::Unary {
                op: UnaryOp::Neg,
                expr: inner,
                ..
            } => match inner.as_ref() {
                Expr::IntLit(n, _) => n.checked_neg(),
                _ => None,
            },
            _ => None,
        };
        if let Some(n) = lit
            && dw.in_range(n)
        {
            return Ok(if n == i128::from(i64::MIN) {
                st_min_lit(IntWidth::Int64)
            } else {
                n.to_string()
            });
        }
    }
    let src_ty = st_infer_ty(expr, None, ctx, locals)
        .ok_or_else(|| unsupported(TARGET, format!("cast to `{ty}`")))?;
    let src_base = ctx.resolve_base(&src_ty);
    if src_base == dst_base {
        return emit_st_expr(expr, Some(ty), ctx, locals, trk);
    }
    let val = emit_st_expr(expr, Some(&src_ty), ctx, locals, trk)?;
    if let (Some(sw), Some(dw)) = (st_int_of(src_base, ctx), st_int_of(dst_base, ctx)) {
        if sw == dw {
            return Ok(val);
        }
        if IntWidth::can_widen(sw, dw) {
            return Ok(format!(
                "{}_TO_{}({val})",
                st_int_width(sw),
                st_int_width(dw)
            ));
        }
        let h = StHelper::IntCast(sw, dw);
        trk.helpers.insert(h);
        return Ok(format!("{}({val})", st_helper_name(h)));
    }
    if let (Some(sf32), Some(df32)) = (st_float_kind(src_base, ctx), st_float_kind(dst_base, ctx)) {
        return match (sf32, df32) {
            (true, false) => Ok(format!("REAL_TO_LREAL({val})")),
            (false, true) => Ok(format!("LREAL_TO_REAL({val})")),
            _ => Ok(val),
        };
    }
    if let (Some(sw), Some(df32)) = (st_int_of(src_base, ctx), st_float_kind(dst_base, ctx)) {
        let dt = if df32 { "REAL" } else { "LREAL" };
        return Ok(format!("{}_TO_{dt}({val})", st_int_width(sw)));
    }
    if let (Some(sf32), Some(dw)) = (st_float_kind(src_base, ctx), st_int_of(dst_base, ctx)) {
        let h = StHelper::FloatToInt {
            is_f32: sf32,
            dst: dw,
        };
        trk.helpers.insert(h);
        return Ok(format!("{}({val})", st_helper_name(h)));
    }
    Err(unsupported(TARGET, format!("cast to `{ty}`")))
}

fn emit_st_binary(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
    trk: &mut StModuleTracker,
) -> Result<String, EmitError> {
    if matches!(op, BinOp::And | BinOp::Or) {
        let b = TypeExpr::named("Bool");
        let l = emit_st_expr(lhs, Some(&b), ctx, locals, trk)?;
        let r = emit_st_expr(rhs, Some(&b), ctx, locals, trk)?;
        let kw = if op == BinOp::And { "AND" } else { "OR" };
        return Ok(format!("({l} {kw} {r})"));
    }
    let op_ty = if !lhs.is_untyped_numeric() {
        st_infer_ty(lhs, expected, ctx, locals)
    } else if !rhs.is_untyped_numeric() {
        st_infer_ty(rhs, expected, ctx, locals)
    } else {
        expected
            .cloned()
            .or_else(|| st_infer_ty(lhs, expected, ctx, locals))
    };
    let l = emit_st_expr(lhs, op_ty.as_ref(), ctx, locals, trk)?;
    let r = emit_st_expr(rhs, op_ty.as_ref(), ctx, locals, trk)?;
    if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem)
        && let Some(w) = op_ty.as_ref().and_then(|t| st_int_of(t, ctx))
    {
        let h = match op {
            BinOp::Add => StHelper::Add(w),
            BinOp::Sub => StHelper::Sub(w),
            BinOp::Mul => StHelper::Mul(w),
            BinOp::Div => StHelper::Div(w),
            BinOp::Rem => StHelper::Mod(w),
            _ => return Err(unsupported(TARGET, format!("operator `{op}`"))),
        };
        trk.helpers.insert(h);
        return Ok(format!("{}({l}, {r})", st_helper_name(h)));
    }
    let op_s = match op {
        BinOp::Eq => "=",
        BinOp::Ne => "<>",
        BinOp::Rem => "MOD",
        _ => &op.to_string(),
    };
    Ok(format!("({l} {op_s} {r})"))
}

pub fn emit_st_expr(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
    trk: &mut StModuleTracker,
) -> Result<String, EmitError> {
    match expr {
        Expr::IntLit(n, _) => {
            if !(i128::from(i64::MIN)..=i128::from(u64::MAX)).contains(n) {
                return Err(unsupported(
                    TARGET,
                    format!("integer literal `{n}` out of 64-bit range"),
                ));
            }
            Ok(n.to_string())
        }
        Expr::FloatLit(v, raw, _) => {
            if !v.is_finite() {
                return Err(unsupported(TARGET, "non-finite float literal"));
            }
            Ok(raw.clone())
        }
        Expr::BoolLit(b, _) => Ok(if *b { "TRUE" } else { "FALSE" }.to_string()),
        Expr::StrLit(_, _) => Err(unsupported(TARGET, "String literal")),
        Expr::Var(v, _) => Ok(v.clone()),
        Expr::UnitWrap { expr, unit, .. } => {
            let base = ctx
                .units
                .get(unit)
                .ok_or_else(|| unsupported(TARGET, format!("unknown unit `{unit}`")))?;
            let _ = st_type(base, ctx)?;
            emit_st_expr(expr, Some(base), ctx, locals, trk)
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
        Expr::Cast { expr, ty, .. } => emit_st_cast(expr, ty, ctx, locals, trk),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
            ..
        } => {
            if let Expr::IntLit(n, _) = inner.as_ref() {
                let neg = n
                    .checked_neg()
                    .ok_or_else(|| unsupported(TARGET, format!("integer literal `-{n}`")))?;
                return Ok(if neg == i128::from(i64::MIN) {
                    st_min_lit(IntWidth::Int64)
                } else {
                    neg.to_string()
                });
            }
            let ty = st_infer_ty(inner, expected, ctx, locals);
            let val = emit_st_expr(inner, ty.as_ref(), ctx, locals, trk)?;
            if let Some(w) = ty.as_ref().and_then(|t| st_int_of(t, ctx))
                && w.is_signed()
            {
                let h = StHelper::Neg(w);
                trk.helpers.insert(h);
                return Ok(format!("{}({val})", st_helper_name(h)));
            }
            Ok(format!("-({val})"))
        }
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
            ..
        } => {
            let b = TypeExpr::named("Bool");
            Ok(format!(
                "NOT ({})",
                emit_st_expr(inner, Some(&b), ctx, locals, trk)?
            ))
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            emit_st_binary(*op, lhs, rhs, expected, ctx, locals, trk)
        }
        Expr::FieldAccess { base, field, .. } => Ok(format!(
            "{}.{field}",
            emit_st_expr(base, None, ctx, locals, trk)?
        )),
        Expr::Call { callee, args, .. } => {
            check_call_aliasing(args, TARGET)?;
            if let Some(rec) = ctx.records.get(callee) {
                trk.ctors.insert(callee.clone());
                let mut ordered = vec![String::new(); rec.fields.len()];
                for (idx, a) in args.iter().enumerate() {
                    let field = st_resolve_ctor_field(&rec.fields, a, idx)?;
                    let pos = rec
                        .fields
                        .iter()
                        .position(|f| f.name == field.name)
                        .ok_or_else(|| {
                            unsupported(TARGET, format!("record field `{}`", field.name))
                        })?;
                    ordered[pos] = emit_st_expr(&a.expr, Some(&field.ty), ctx, locals, trk)?;
                }
                return Ok(format!("SAL_MK_{callee}({})", ordered.join(", ")));
            }
            let Some(sig) = ctx.functions.get(callee) else {
                return Err(unsupported(TARGET, format!("call to `{callee}`")));
            };
            let mut rendered = Vec::with_capacity(args.len());
            for (idx, a) in args.iter().enumerate() {
                let exp = sig.params.get(idx).map(|p| &p.ty);
                rendered.push(emit_st_expr(&a.expr, exp, ctx, locals, trk)?);
            }
            Ok(format!("{callee}({})", rendered.join(", ")))
        }
        Expr::MethodCall { method, .. } => {
            Err(unsupported(TARGET, format!("method call `.{method}(...)`")))
        }
    }
}
