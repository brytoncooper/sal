use super::kotlin_call::{emit_kt_call, emit_kt_cast};
use super::{TARGET, kt_ident, kt_type};
use crate::emit::{EmitContext, EmitError, escape_quoted_str, format_f32_lit, unsupported};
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

pub fn emit_kt_str_lit(s: &str) -> String {
    escape_quoted_str(s, |out, c| match c {
        '$' => {
            out.push_str("\\$");
            true
        }
        c if c.is_control() => {
            let _ = write!(out, "\\u{:04x}", u32::from(c));
            true
        }
        _ => false,
    })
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
    if expected.is_some_and(|e| ctx.is_decimal(e)) {
        return Ok(format!("salDecLit(\"{lit}\")"));
    }
    if expected.is_some_and(|e| ctx.is_float32(e)) {
        return Ok(format_f32_lit(&lit, "f"));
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
    let op_ty = ctx.binary_operand_type(op, lhs, rhs, expected, locals);
    let l = emit_kt_expr(lhs, op_ty.as_ref(), ctx, locals)?;
    let r = emit_kt_expr(rhs, op_ty.as_ref(), ctx, locals)?;
    // @sace-calls kt_is_aggregate
    if matches!(op, BinOp::Eq | BinOp::Ne) && op_ty.as_ref().is_some_and(|t| super::kotlin_agg::kt_is_aggregate(t, ctx)) {
        let neg = if op == BinOp::Ne { "!" } else { "" };
        return Ok(format!("{neg}salEq({l}, {r})"));
    }
    if op_ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) {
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
            BinOp::And | BinOp::Or | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => Err(unsupported(TARGET, format!("Decimal `{op}`"))),
        };
    }
    if is_arith && let Some(w) = op_ty.as_ref().and_then(|t| ctx.int_width(t)) {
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
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => return Err(unsupported(TARGET, format!("bitwise `{op}`"))),
    };
    Ok(format!("(({l}) {tok} ({r}))"))
}

// @sace-calls emit_kt_bit_not
// @sace-calls emit_kt_bitwise
// @sace-calls emit_kt_array_lit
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
                return Ok(format!("{}.{}", kt_ident(choice), kt_ident(v)));
            }
            Ok(kt_ident(v))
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
            UnaryOp::BitNot => super::kotlin_p111::emit_kt_bit_not(expr, expected, ctx, locals),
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
                let inner_ty = ctx.infer_expr_type(expr, locals).or_else(|| expected.cloned());
                let inner = emit_kt_expr(expr, inner_ty.as_ref(), ctx, locals)?;
                if inner_ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) {
                    return Ok(format!("salDecNeg({inner})"));
                }
                if let Some(w) = inner_ty.as_ref().and_then(|t| ctx.int_width(t))
                    && w.is_signed()
                {
                    return Ok(format!("salNeg{}({inner})", kt_int_tag(w)));
                }
                Ok(format!("-({inner})"))
            }
        },
        Expr::Binary { op, lhs, rhs, .. } if op.is_bitwise() => super::kotlin_p111::emit_kt_bitwise((*op, lhs, rhs), expected, ctx, locals),
        Expr::Binary { op, lhs, rhs, .. } => emit_kt_binary(*op, lhs, rhs, expected, ctx, locals),
        Expr::FieldAccess { base, field, .. } => {
            let b = emit_kt_expr(base, None, ctx, locals)?;
            Ok(format!("{b}.{}", kt_ident(field)))
        }
        Expr::Call { callee, args, .. } => emit_kt_call(callee, args, expected, ctx, locals),
        Expr::MethodCall { method, .. } => {
            Err(unsupported(TARGET, format!("method call `.{method}(...)`")))
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
        Expr::If { .. } | Expr::Match { .. } => Err(unsupported(TARGET, "if/match expressions")),
        Expr::ArrayLit { elements, .. } => super::kotlin_p111::emit_kt_array_lit(elements, expected, ctx, locals),
    }
}
