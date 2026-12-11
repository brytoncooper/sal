use super::swift_call::emit_swift_call;
use super::{TARGET, swift_ident, swift_type};
use crate::emit::{EmitContext, EmitError, escape_quoted_str, unsupported};
use sal_core::ast::{BinOp, Expr, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub fn swift_int_name(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "Int8",
        IntWidth::Int16 => "Int16",
        IntWidth::Int32 => "Int32",
        IntWidth::Int64 => "Int64",
        IntWidth::UInt8 => "UInt8",
        IntWidth::UInt16 => "UInt16",
        IntWidth::UInt32 => "UInt32",
        IntWidth::UInt64 => "UInt64",
    }
}

pub fn emit_swift_str_lit(s: &str) -> String {
    escape_quoted_str(s, |out, c| match c {
        '\0' => {
            out.push_str("\\0");
            true
        }
        c if c.is_control() => {
            let _ = write!(out, "\\u{{{:x}}}", u32::from(c));
            true
        }
        _ => false,
    })
}

pub fn format_swift_width_lit(w: IntWidth, n: i128) -> String {
    match w {
        IntWidth::Int64 if n == i128::from(i64::MIN) => "Int64.min".to_string(),
        IntWidth::Int32 if n == i128::from(i32::MIN) => "Int32.min".to_string(),
        IntWidth::Int16 if n == i128::from(i16::MIN) => "Int16.min".to_string(),
        IntWidth::Int8 if n == i128::from(i8::MIN) => "Int8.min".to_string(),
        _ => format!("{}({n})", swift_int_name(w)),
    }
}

pub fn emit_swift_int_lit(
    n: i128,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
) -> Result<String, EmitError> {
    if let Some(exp) = expected {
        match ctx.resolve_base(exp) {
            TypeExpr::Named(name) if name == "Decimal" => {
                return Ok(format!("salDecLit(\"{n}\")"));
            }
            TypeExpr::Named(name) if name == "Float32" => return Ok(format!("Float({n})")),
            TypeExpr::Named(name) if matches!(name.as_str(), "Float" | "Float64") => {
                return Ok(format!("Double({n})"));
            }
            TypeExpr::Named(name) => {
                if let Some(w) = IntWidth::from_type_name(name) {
                    if !w.in_range(n) {
                        return Err(unsupported(
                            TARGET,
                            format!("integer literal `{n}` out of `{name}` range"),
                        ));
                    }
                    return Ok(format_swift_width_lit(w, n));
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
    Ok(format_swift_width_lit(IntWidth::Int64, n))
}

pub fn emit_swift_float_lit(
    v: f64,
    raw: &str,
    neg: bool,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
) -> Result<String, EmitError> {
    if !v.is_finite() {
        return Err(unsupported(TARGET, "non-finite float literal"));
    }
    let signed = if neg { format!("-{raw}") } else { raw.to_string() };
    if expected.is_some_and(|e| ctx.is_decimal(e)) {
        return Ok(format!("salDecLit(\"{signed}\")"));
    }
    if expected.is_some_and(|e| ctx.is_float32(e)) {
        return Ok(format!("Float({signed})"));
    }
    Ok(format!("Double({signed})"))
}

pub fn emit_swift_cast(
    expr: &Expr,
    ty: &TypeExpr,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    let dst_swift = swift_type(ty, ctx)?;
    let dst_base = ctx.resolve_base(ty);
    if ctx.is_decimal(dst_base) {
        if let Expr::FloatLit(v, raw, _) = expr {
            return emit_swift_float_lit(*v, raw, false, Some(dst_base), ctx);
        }
        if let Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
            ..
        } = expr
            && let Expr::FloatLit(v, raw, _) = inner.as_ref()
        {
            return emit_swift_float_lit(*v, raw, true, Some(dst_base), ctx);
        }
    }
    let Some(src_ty) = ctx.infer_expr_type(expr, locals) else {
        return Err(unsupported(TARGET, format!("cast to `{ty}`")));
    };
    let src_base = ctx.resolve_base(&src_ty);
    let inner = emit_swift_expr(expr, None, ctx, locals)?;
    if src_base == dst_base {
        return Ok(inner);
    }
    let (TypeExpr::Named(sn), TypeExpr::Named(dn)) = (src_base, dst_base) else {
        return Err(unsupported(TARGET, format!("cast to `{ty}`")));
    };
    let src_int = IntWidth::from_type_name(sn);
    let dst_int = IntWidth::from_type_name(dn);
    let src_flt = matches!(sn.as_str(), "Float" | "Float32" | "Float64");
    let dst_flt = matches!(dn.as_str(), "Float" | "Float32" | "Float64");
    match (src_int, dst_int, sn.as_str(), dn.as_str()) {
        (Some(sw), Some(dw), _, _) if sw == dw => Ok(inner),
        (Some(_), Some(_), _, _) => Ok(format!("{dst_swift}(exactly: ({inner}))!")),
        (_, Some(_), "Float" | "Float32" | "Float64", _) => {
            Ok(format!("{dst_swift}(({inner}))"))
        }
        (_, Some(_), "Decimal", _) => Ok(format!("salDecToInt(({inner}), {dst_swift}.self)")),
        (Some(_), _, _, "Decimal") => Ok(format!("salCheckDec(Decimal(({inner})))")),
        (_, _, "Decimal", _) if dst_flt => {
            Ok(format!("{dst_swift}(truncating: NSDecimalNumber(decimal: ({inner})))"))
        }
        (_, _, _, "Decimal") if src_flt => Ok(format!("salFloatToDec(Double(({inner})))")),
        (Some(_), _, _, _) if dst_flt => Ok(format!("{dst_swift}(({inner}))")),
        _ if src_flt && dst_flt => Ok(format!("{dst_swift}(({inner}))")),
        _ => Err(unsupported(TARGET, format!("cast from `{sn}` to `{dn}`"))),
    }
}

fn emit_swift_checked_int(width: IntWidth, operation: &str) -> String {
    let ty = swift_int_name(width);
    format!(
        "({{ (checked: (partialValue: {ty}, overflow: Bool)) in precondition(!checked.overflow, \"SAL integer overflow\"); return checked.partialValue }})({operation})"
    )
}

// @sace-calls emit_swift_checked_int
// @sace-calls swift_value_compare
pub fn emit_swift_binary(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    if matches!(op, BinOp::And | BinOp::Or) {
        let l = emit_swift_expr(lhs, Some(&TypeExpr::named("Bool")), ctx, locals)?;
        let r = emit_swift_expr(rhs, Some(&TypeExpr::named("Bool")), ctx, locals)?;
        let tok = if op == BinOp::And { "&&" } else { "||" };
        return Ok(format!("(({l}) {tok} ({r}))"));
    }
    let op_ty = ctx.binary_operand_type(op, lhs, rhs, expected, locals);
    let l = emit_swift_expr(lhs, op_ty.as_ref(), ctx, locals)?;
    let r = emit_swift_expr(rhs, op_ty.as_ref(), ctx, locals)?;
    if op_ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) {
        match op {
            BinOp::Add => return Ok(format!("salDecAdd({l}, {r})")),
            BinOp::Sub => return Ok(format!("salDecSub({l}, {r})")),
            BinOp::Mul => return Ok(format!("salDecMul({l}, {r})")),
            BinOp::Div | BinOp::Rem => {
                return Err(unsupported(TARGET, format!("Decimal operator `{op}`")));
            }
            _ => {}
        }
    }
    if matches!(op, BinOp::Div | BinOp::Rem)
        && !op_ty.as_ref().is_some_and(|t| {
            matches!(
                ctx.resolve_base(t),
                TypeExpr::Named(n) if matches!(n.as_str(), "Float" | "Float32" | "Float64")
            )
        })
    {
        let helper = if op == BinOp::Div { "salDiv" } else { "salRem" };
        return Ok(format!("{helper}({l}, {r})"));
    }
    if let Some(width) = op_ty.as_ref().and_then(|ty| ctx.int_width(ty)) {
        // Swift diagnoses a guaranteed overflow in a literal operator at compile
        // time. Reporting overflow explicitly keeps SAL's runtime fault semantics.
        let method = match op {
            BinOp::Add => Some(format!("addingReportingOverflow({r})")),
            BinOp::Sub => Some(format!("subtractingReportingOverflow({r})")),
            BinOp::Mul => Some(format!("multipliedReportingOverflow(by: {r})")),
            _ => None,
        };
        if let Some(method) = method {
            return Ok(emit_swift_checked_int(width, &format!("({l}).{method}")));
        }
    }
    if let Some(cmp) = super::swift_p111::swift_value_compare(op, op_ty.as_ref(), &l, &r, ctx) {
        return Ok(cmp);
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

// @sace-calls emit_swift_checked_int
// @sace-calls emit_swift_bit_not
// @sace-calls emit_swift_bitwise
// @sace-calls emit_swift_array_lit
pub fn emit_swift_expr(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    match expr {
        Expr::IntLit(n, _) => emit_swift_int_lit(*n, expected, ctx),
        Expr::FloatLit(v, raw, _) => emit_swift_float_lit(*v, raw, false, expected, ctx),
        Expr::BoolLit(b, _) => Ok(b.to_string()),
        Expr::StrLit(s, _) => Ok(emit_swift_str_lit(s)),
        Expr::Var(v, _) => {
            if v == "Unit" {
                return Ok("()".to_string());
            }
            if !locals.contains_key(v)
                && let Some(choice) = ctx.variants.get(v)
            {
                return Ok(format!("{}.{}", swift_ident(choice), swift_ident(v)));
            }
            Ok(swift_ident(v))
        }
        Expr::UnitWrap { expr, unit, .. } => {
            let base = ctx
                .units
                .get(unit)
                .ok_or_else(|| unsupported(TARGET, format!("unknown unit `{unit}`")))?;
            let _ = swift_type(base, ctx)?;
            emit_swift_expr(expr, Some(base), ctx, locals)
        }
        Expr::Cast { expr, ty, .. } => emit_swift_cast(expr, ty, ctx, locals),
        Expr::Unary { op, expr, .. } => match op {
            UnaryOp::Not => Ok(format!("!({})", emit_swift_expr(expr, None, ctx, locals)?)),
            UnaryOp::BitNot => super::swift_p111::emit_swift_bit_not(expr, expected, ctx, locals),
            UnaryOp::Neg => {
                if let Expr::IntLit(n, _) = expr.as_ref() {
                    let neg = n
                        .checked_neg()
                        .ok_or_else(|| unsupported(TARGET, "integer literal negation overflow"))?;
                    return emit_swift_int_lit(neg, expected, ctx);
                }
                if let Expr::FloatLit(v, raw, _) = expr.as_ref() {
                    return emit_swift_float_lit(*v, raw, true, expected, ctx);
                }
                let inner_ty = ctx.infer_expr_type(expr, locals).or_else(|| expected.cloned());
                let inner = emit_swift_expr(expr, inner_ty.as_ref(), ctx, locals)?;
                if inner_ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) {
                    Ok(format!("salCheckDec(-({inner}))"))
                } else if let Some(width) = inner_ty.as_ref().and_then(|ty| ctx.int_width(ty)) {
                    Ok(emit_swift_checked_int(
                        width,
                        &format!("({inner}).multipliedReportingOverflow(by: -1)"),
                    ))
                } else {
                    Ok(format!("-({inner})"))
                }
            }
        },
        Expr::Binary { op, lhs, rhs, .. } if op.is_bitwise() => {
            super::swift_p111::emit_swift_bitwise((*op, lhs, rhs), expected, ctx, locals)
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            emit_swift_binary(*op, lhs, rhs, expected, ctx, locals)
        }
        Expr::FieldAccess { base, field, .. } => {
            let b = emit_swift_expr(base, None, ctx, locals)?;
            Ok(format!("{b}.{}", swift_ident(field)))
        }
        Expr::Call { callee, args, .. } => emit_swift_call(callee, args, expected, ctx, locals),
        Expr::MethodCall { method, .. } => {
            Err(unsupported(TARGET, format!("method call `.{method}(...)`")))
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
        Expr::If { .. } | Expr::Match { .. } => Err(unsupported(TARGET, "if/match expressions")),
        Expr::ArrayLit { elements, .. } => super::swift_p111::emit_swift_array_lit(elements, expected, ctx, locals),
    }
}
