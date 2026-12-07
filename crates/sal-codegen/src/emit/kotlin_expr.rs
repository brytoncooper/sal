use super::kotlin_call::{emit_kt_call, emit_kt_cast};
use super::{TARGET, kt_type};
use crate::emit::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, Expr, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub fn kt_int_tag(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "I8",
        IntWidth::Int16 => "I16",
        IntWidth::Int32 => "I32",
        IntWidth::Int64 => "I64",
        IntWidth::UInt8 => "U8",
        IntWidth::UInt16 => "U16",
        IntWidth::UInt32 => "U32",
        IntWidth::UInt64 => "U64",
    }
}

pub fn kt_to_method(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "toByte",
        IntWidth::Int16 => "toShort",
        IntWidth::Int32 => "toInt",
        IntWidth::Int64 => "toLong",
        IntWidth::UInt8 => "toUByte",
        IntWidth::UInt16 => "toUShort",
        IntWidth::UInt32 => "toUInt",
        IntWidth::UInt64 => "toULong",
    }
}

pub fn kt_is_decimal(ty: &TypeExpr, ctx: &EmitContext) -> bool {
    matches!(ctx.resolve_base(ty), TypeExpr::Named(n) if n == "Decimal")
}

pub fn resolve_kt_expr_ty(
    expr: &Expr,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Option<TypeExpr> {
    match expr {
        Expr::Call { callee, args, .. } => match callee.as_str() {
            "decimalFromInt" | "decimalFromScaled" | "decimalAdd" | "decimalSub" | "decimalMul" => {
                Some(TypeExpr::named("Decimal"))
            }
            "decimalEquals" | "decimalLessThan" | "stringEquals" => Some(TypeExpr::named("Bool")),
            "decimalMantissa" | "decimalScale" | "stringLength" | "bytesLength" => {
                Some(TypeExpr::named("Int"))
            }
            "stringConcat" => Some(TypeExpr::named("String")),
            "bytesGet" => Some(TypeExpr::named("UInt8")),
            "arrayGet" if args.len() == 2 => {
                let arr_ty = resolve_kt_expr_ty(&args[0].expr, ctx, locals)?;
                match ctx.resolve_base(&arr_ty) {
                    TypeExpr::Array { elem, .. } => Some((**elem).clone()),
                    _ => None,
                }
            }
            _ => ctx.infer_call_type(callee, args, locals),
        },
        Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => resolve_kt_expr_ty(inner, ctx, locals),
        Expr::Binary { op, lhs, rhs, .. } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                if lhs.is_untyped_numeric() && !rhs.is_untyped_numeric() {
                    resolve_kt_expr_ty(rhs, ctx, locals)
                } else {
                    resolve_kt_expr_ty(lhs, ctx, locals)
                }
            }
            _ => Some(TypeExpr::named("Bool")),
        },
        Expr::FieldAccess { base, field, .. } => {
            let bty = resolve_kt_expr_ty(base, ctx, locals)?;
            let TypeExpr::Named(rname) = ctx.resolve_base(&bty) else {
                return None;
            };
            ctx.records
                .get(rname)?
                .fields
                .iter()
                .find(|f| f.name == *field)
                .map(|f| f.ty.clone())
        }
        _ => ctx.infer_expr_type(expr, locals),
    }
}

pub fn emit_kt_str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '$' => out.push_str("\\$"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn format_kt_int(w: IntWidth, n: i128) -> String {
    match w {
        IntWidth::Int64 if n == i128::from(i64::MIN) => "Long.MIN_VALUE".to_string(),
        IntWidth::Int64 => format!("{n}L"),
        IntWidth::Int32 if n == i128::from(i32::MIN) => "Int.MIN_VALUE".to_string(),
        IntWidth::Int32 => format!("{n}"),
        IntWidth::Int16 if n == i128::from(i16::MIN) => "Short.MIN_VALUE".to_string(),
        IntWidth::Int16 => format!("({n}).toShort()"),
        IntWidth::Int8 if n == i128::from(i8::MIN) => "Byte.MIN_VALUE".to_string(),
        IntWidth::Int8 => format!("({n}).toByte()"),
        IntWidth::UInt64 => format!("{n}uL"),
        IntWidth::UInt32 => format!("{n}u"),
        IntWidth::UInt16 => format!("({n}u).toUShort()"),
        IntWidth::UInt8 => format!("({n}u).toUByte()"),
    }
}

pub fn emit_kt_int_lit(
    n: i128,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
) -> Result<String, EmitError> {
    if let Some(exp) = expected {
        match ctx.resolve_base(exp) {
            TypeExpr::Named(name) if name == "Decimal" => return Ok(format!("salDecLit(\"{n}\")")),
            TypeExpr::Named(name) if name == "Float32" => return Ok(format!("{n}.0f")),
            TypeExpr::Named(name) if matches!(name.as_str(), "Float" | "Float64") => {
                return Ok(format!("{n}.0"));
            }
            TypeExpr::Named(name) => {
                if let Some(w) = IntWidth::from_type_name(name) {
                    if !w.in_range(n) {
                        return Err(unsupported(
                            TARGET,
                            format!("integer literal `{n}` out of `{name}` range"),
                        ));
                    }
                    return Ok(format_kt_int(w, n));
                }
            }
            _ => {}
        }
    }
    if !IntWidth::Int64.in_range(n) {
        return Err(unsupported(
            TARGET,
            format!("integer literal `{n}` out of 64-bit signed range"),
        ));
    }
    Ok(format_kt_int(IntWidth::Int64, n))
}

pub fn emit_kt_float_lit(
    v: f64,
    raw: &str,
    neg: bool,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
) -> Result<String, EmitError> {
    if !v.is_finite() {
        return Err(unsupported(TARGET, "non-finite float literal"));
    }
    let lit = if neg { format!("-{raw}") } else { raw.to_string() };
    if let Some(exp) = expected {
        match ctx.resolve_base(exp) {
            TypeExpr::Named(n) if n == "Decimal" => return Ok(format!("salDecLit(\"{lit}\")")),
            TypeExpr::Named(n) if n == "Float32" => return Ok(format!("{lit}f")),
            _ => {}
        }
    }
    Ok(lit)
}

pub fn emit_kt_binary(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    if matches!(op, BinOp::And | BinOp::Or) {
        let l = emit_kt_expr(lhs, Some(&TypeExpr::named("Bool")), ctx, locals)?;
        let r = emit_kt_expr(rhs, Some(&TypeExpr::named("Bool")), ctx, locals)?;
        let tok = if op == BinOp::And { "&&" } else { "||" };
        return Ok(format!("(({l}) {tok} ({r}))"));
    }
    let is_arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
    let exp_num = expected.filter(|t| {
        matches!(
            ctx.resolve_base(t),
            TypeExpr::Named(n)
                if IntWidth::from_type_name(n).is_some()
                    || matches!(n.as_str(), "Float" | "Float32" | "Float64" | "Decimal")
        )
    });
    let op_ty = if is_arith && exp_num.is_some() {
        exp_num.cloned()
    } else if lhs.is_untyped_numeric() && !rhs.is_untyped_numeric() {
        resolve_kt_expr_ty(rhs, ctx, locals)
    } else {
        resolve_kt_expr_ty(lhs, ctx, locals).or_else(|| resolve_kt_expr_ty(rhs, ctx, locals))
    };
    let l = emit_kt_expr(lhs, op_ty.as_ref(), ctx, locals)?;
    let r = emit_kt_expr(rhs, op_ty.as_ref(), ctx, locals)?;
    if let Some(t) = op_ty.as_ref() {
        match ctx.resolve_base(t) {
            TypeExpr::Named(n) if n == "Decimal" => {
                return match op {
                    BinOp::Add => Ok(format!("salDecAdd({l}, {r})")),
                    BinOp::Sub => Ok(format!("salDecSub({l}, {r})")),
                    BinOp::Mul => Ok(format!("salDecMul({l}, {r})")),
                    BinOp::Div | BinOp::Rem => Err(unsupported(TARGET, format!("Decimal `{op}`"))),
                    BinOp::Eq => Ok(format!("(({l}).compareTo({r}) == 0)")),
                    BinOp::Ne => Ok(format!("(({l}).compareTo({r}) != 0)")),
                    BinOp::Lt => Ok(format!("(({l}).compareTo({r}) < 0)")),
                    BinOp::Le => Ok(format!("(({l}).compareTo({r}) <= 0)")),
                    BinOp::Gt => Ok(format!("(({l}).compareTo({r}) > 0)")),
                    BinOp::Ge => Ok(format!("(({l}).compareTo({r}) >= 0)")),
                    BinOp::And | BinOp::Or => Err(unsupported(TARGET, format!("Decimal `{op}`"))),
                };
            }
            TypeExpr::Named(n) if is_arith => {
                if let Some(w) = IntWidth::from_type_name(n) {
                    let fn_op = match op {
                        BinOp::Add => "Add",
                        BinOp::Sub => "Sub",
                        BinOp::Mul => "Mul",
                        BinOp::Div => "Div",
                        BinOp::Rem => "Rem",
                        _ => "",
                    };
                    return Ok(format!("sal{fn_op}{}({l}, {r})", kt_int_tag(w)));
                }
            }
            _ => {}
        }
    }
    let tok = match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
    };
    Ok(format!("(({l}) {tok} ({r}))"))
}

pub fn emit_kt_expr(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    match expr {
        Expr::IntLit(n, _) => emit_kt_int_lit(*n, expected, ctx),
        Expr::FloatLit(v, raw, _) => emit_kt_float_lit(*v, raw, false, expected, ctx),
        Expr::BoolLit(b, _) => Ok(b.to_string()),
        Expr::StrLit(s, _) => Ok(emit_kt_str_lit(s)),
        Expr::Var(v, _) => {
            if v == "Unit" {
                return Ok("Unit".to_string());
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
            let _ = kt_type(base, ctx)?;
            emit_kt_expr(expr, Some(base), ctx, locals)
        }
        Expr::Cast { expr, ty, .. } => emit_kt_cast(expr, ty, ctx, locals),
        Expr::Unary { op, expr, .. } => match op {
            UnaryOp::Not => Ok(format!("!({})", emit_kt_expr(expr, None, ctx, locals)?)),
            UnaryOp::Neg => {
                if let Expr::IntLit(n, _) = expr.as_ref() {
                    let neg = n
                        .checked_neg()
                        .ok_or_else(|| unsupported(TARGET, "integer literal negation overflow"))?;
                    return emit_kt_int_lit(neg, expected, ctx);
                }
                if let Expr::FloatLit(v, raw, _) = expr.as_ref() {
                    return emit_kt_float_lit(*v, raw, true, expected, ctx);
                }
                let inner_ty = resolve_kt_expr_ty(expr, ctx, locals).or_else(|| expected.cloned());
                let inner = emit_kt_expr(expr, inner_ty.as_ref(), ctx, locals)?;
                if let Some(t) = inner_ty.as_ref()
                    && let TypeExpr::Named(n) = ctx.resolve_base(t)
                {
                    if n == "Decimal" {
                        return Ok(format!("salDecNeg({inner})"));
                    }
                    if let Some(w) = IntWidth::from_type_name(n)
                        && w.is_signed()
                    {
                        return Ok(format!("salNeg{}({inner})", kt_int_tag(w)));
                    }
                }
                Ok(format!("-({inner})"))
            }
        },
        Expr::Binary { op, lhs, rhs, .. } => emit_kt_binary(*op, lhs, rhs, expected, ctx, locals),
        Expr::FieldAccess { base, field, .. } => {
            let b = emit_kt_expr(base, None, ctx, locals)?;
            Ok(format!("{b}.{field}"))
        }
        Expr::Call { callee, args, .. } => emit_kt_call(callee, args, ctx, locals),
        Expr::MethodCall { method, .. } => {
            Err(unsupported(TARGET, format!("method call `.{method}(...)`")))
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
    }
}
