use super::kotlin_expr::{
    emit_kt_expr, emit_kt_float_lit, kt_to_method,
};
use super::{TARGET, kt_ident, kt_type};
use crate::emit::{EmitContext, EmitError, check_call_aliasing, unsupported};
use sal_core::ast::{CallArg, Expr, Field, ParamMode, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

pub fn kt_copy_if_record(expr: &Expr, ty: &TypeExpr, rendered: String, ctx: &EmitContext) -> String {
    if ctx.is_record_type(ty) && matches!(expr, Expr::Var(_, _) | Expr::FieldAccess { .. }) {
        format!("({rendered}).deepCopy()")
    } else {
        rendered
    }
}

pub fn emit_kt_int_cast(inner: &str, sw: IntWidth, dw: IntWidth) -> String {
    if sw == dw {
        return inner.to_string();
    }
    let to_m = kt_to_method(dw);
    if IntWidth::can_widen(sw, dw) {
        return format!("({inner}).{to_m}()");
    }
    match (sw.is_signed(), dw.is_signed()) {
        (true, true) => format!(
            "salCheckSigned(({inner}).toLong(), {}, {}L).{to_m}()",
            super::kotlin_expr::format_kt_int(IntWidth::Int64, dw.min_val()),
            dw.max_val()
        ),
        (true, false) if dw == IntWidth::UInt64 => format!("salSignedToU64(({inner}).toLong())"),
        (true, false) => format!("salCheckUnsigned(({inner}).toLong(), {}L).{to_m}()", dw.max_val()),
        (false, true) if sw == IntWidth::UInt64 => {
            format!("salU64ToSigned(({inner}), {}L).{to_m}()", dw.max_val())
        }
        (false, true) => format!("salCheckSigned(({inner}).toLong(), 0L, {}L).{to_m}()", dw.max_val()),
        (false, false) if sw == IntWidth::UInt64 => {
            format!("salU64ToUnsigned(({inner}), {}uL).{to_m}()", dw.max_val())
        }
        (false, false) => format!("salCheckUnsigned(({inner}).toLong(), {}L).{to_m}()", dw.max_val()),
    }
}

pub fn emit_kt_cast(
    expr: &Expr,
    ty: &TypeExpr,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    let _ = kt_type(ty, ctx)?;
    let dst_base = ctx.resolve_base(ty);
    if ctx.is_decimal(dst_base) {
        if let Expr::FloatLit(v, raw, _) = expr {
            return emit_kt_float_lit(*v, raw, false, Some(dst_base), ctx);
        }
        if let Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } = expr
            && let Expr::FloatLit(v, raw, _) = inner.as_ref()
        {
            return emit_kt_float_lit(*v, raw, true, Some(dst_base), ctx);
        }
    }
    let Some(src_ty) = ctx.infer_expr_type(expr, locals) else {
        return Err(unsupported(TARGET, format!("cast to `{ty}`")));
    };
    let src_base = ctx.resolve_base(&src_ty);
    let inner = emit_kt_expr(expr, None, ctx, locals)?;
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
        (Some(sw), Some(dw), _, _) => Ok(emit_kt_int_cast(&inner, sw, dw)),
        (_, Some(IntWidth::UInt64), "Float" | "Float32" | "Float64", _) => {
            Ok(format!("salFloatToU64(({inner}).toDouble())"))
        }
        (_, Some(dw), "Float" | "Float32" | "Float64", _) => {
            let (lo, lo_inc, hi) = match dw {
                IntWidth::Int8 => ("-129.0", false, "128.0"),
                IntWidth::Int16 => ("-32769.0", false, "32768.0"),
                IntWidth::Int32 => ("-2147483649.0", false, "2147483648.0"),
                IntWidth::Int64 => ("-9223372036854775808.0", true, "9223372036854775808.0"),
                IntWidth::UInt8 => ("-1.0", false, "256.0"),
                IntWidth::UInt16 => ("-1.0", false, "65536.0"),
                IntWidth::UInt32 | IntWidth::UInt64 => ("-1.0", false, "4294967296.0"),
            };
            Ok(format!("salFloatToSigned(({inner}).toDouble(), {lo}, {lo_inc}, {hi}).{}()", kt_to_method(dw)))
        }
        (_, Some(dw), "Decimal", _) => Ok(match dw {
            IntWidth::UInt64 => format!("salDecToU64({inner})"),
            _ => format!(
                "salDecToSigned(({inner}), {}, {}L).{}()",
                super::kotlin_expr::format_kt_int(IntWidth::Int64, dw.min_val()),
                dw.max_val(),
                kt_to_method(dw)
            ),
        }),
        (Some(IntWidth::UInt64), _, _, "Decimal") => Ok(format!("salCheckDec(BigDecimal(({inner}).toString()))")),
        (Some(_), _, _, "Decimal") => Ok(format!("salCheckDec(BigDecimal.valueOf(({inner}).toLong()))")),
        (_, _, _, "Decimal") if src_flt => Ok(format!("salFloatToDec(({inner}).toDouble())")),
        (_, _, "Decimal", "Float32") => Ok(format!("({inner}).toFloat()")),
        (_, _, "Decimal", "Float" | "Float64") => Ok(format!("({inner}).toDouble()")),
        (Some(_), _, _, "Float32") => Ok(format!("({inner}).toFloat()")),
        (Some(_), _, _, "Float" | "Float64") => Ok(format!("({inner}).toDouble()")),
        (_, _, _, "Float32") if src_flt => Ok(format!("({inner}).toFloat()")),
        (_, _, _, "Float" | "Float64") if src_flt => Ok(format!("({inner}).toDouble()")),
        _ if src_flt && dst_flt => Ok(inner),
        _ => Err(unsupported(TARGET, format!("cast from `{sn}` to `{dn}`"))),
    }
}

pub fn emit_kt_ctor(
    prefix: &str,
    fields: &[Field],
    args: &[CallArg],
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    if fields.is_empty() && args.is_empty() {
        return Ok(prefix.to_string());
    }
    if fields.len() != args.len() {
        return Err(unsupported(TARGET, format!("constructor `{prefix}` arity mismatch")));
    }
    let named = args.iter().any(|a| a.name.is_some());
    let mut parts = Vec::with_capacity(fields.len());
    for (i, field) in fields.iter().enumerate() {
        let arg = if named {
            args.iter()
                .find(|a| a.name.as_deref() == Some(field.name.as_str()))
                .ok_or_else(|| {
                    unsupported(TARGET, format!("missing field `{}` in `{prefix}`", field.name))
                })?
        } else {
            &args[i]
        };
        let raw = emit_kt_expr(&arg.expr, Some(&field.ty), ctx, locals)?;
        let val = kt_copy_if_record(&arg.expr, &field.ty, raw, ctx);
        parts.push(format!("{} = {val}", kt_ident(&field.name)));
    }
    Ok(format!("{prefix}({})", parts.join(", ")))
}

pub fn emit_kt_builtin(
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<Option<String>, EmitError> {
    let dec = TypeExpr::named("Decimal");
    let i64_ty = TypeExpr::named("Int");
    let rendered = match (callee, args) {
        ("arrayLength", [a]) => {
            format!("({}).size.toLong()", emit_kt_expr(&a.expr, None, ctx, locals)?)
        }
        ("arrayGet", [a, i]) => format!(
            "({})[salCheckSigned(({}), 0L, Int.MAX_VALUE.toLong()).toInt()]",
            emit_kt_expr(&a.expr, None, ctx, locals)?,
            emit_kt_expr(&i.expr, Some(&i64_ty), ctx, locals)?
        ),
        ("decimalFromInt", [v]) => format!(
            "salCheckDec(BigDecimal.valueOf({}))",
            emit_kt_expr(&v.expr, Some(&i64_ty), ctx, locals)?
        ),
        ("decimalFromScaled", [m, s]) => format!(
            "salDecFromScaled({}, {})",
            emit_kt_expr(&m.expr, Some(&i64_ty), ctx, locals)?,
            emit_kt_expr(&s.expr, Some(&i64_ty), ctx, locals)?
        ),
        ("decimalAdd", [a, b]) => format!(
            "salDecAdd({}, {})",
            emit_kt_expr(&a.expr, Some(&dec), ctx, locals)?,
            emit_kt_expr(&b.expr, Some(&dec), ctx, locals)?
        ),
        ("decimalSub", [a, b]) => format!(
            "salDecSub({}, {})",
            emit_kt_expr(&a.expr, Some(&dec), ctx, locals)?,
            emit_kt_expr(&b.expr, Some(&dec), ctx, locals)?
        ),
        ("decimalMul", [a, b]) => format!(
            "salDecMul({}, {})",
            emit_kt_expr(&a.expr, Some(&dec), ctx, locals)?,
            emit_kt_expr(&b.expr, Some(&dec), ctx, locals)?
        ),
        ("decimalEquals", [a, b]) => format!(
            "(({}).compareTo({}) == 0)",
            emit_kt_expr(&a.expr, Some(&dec), ctx, locals)?,
            emit_kt_expr(&b.expr, Some(&dec), ctx, locals)?
        ),
        ("decimalLessThan", [a, b]) => format!(
            "(({}).compareTo({}) < 0)",
            emit_kt_expr(&a.expr, Some(&dec), ctx, locals)?,
            emit_kt_expr(&b.expr, Some(&dec), ctx, locals)?
        ),
        ("decimalMantissa", [v]) => {
            format!("salDecMantissa({})", emit_kt_expr(&v.expr, Some(&dec), ctx, locals)?)
        }
        ("decimalScale", [v]) => {
            format!("salDecScale({})", emit_kt_expr(&v.expr, Some(&dec), ctx, locals)?)
        }
        ("stringLength", [s]) => format!(
            "({}).toByteArray(Charsets.UTF_8).size.toLong()",
            emit_kt_expr(&s.expr, None, ctx, locals)?
        ),
        ("stringEquals", [a, b]) => format!(
            "(({}) == ({}))",
            emit_kt_expr(&a.expr, None, ctx, locals)?,
            emit_kt_expr(&b.expr, None, ctx, locals)?
        ),
        ("stringConcat", [a, b]) => format!(
            "(({}) + ({}))",
            emit_kt_expr(&a.expr, None, ctx, locals)?,
            emit_kt_expr(&b.expr, None, ctx, locals)?
        ),
        ("bytesLength", [b]) => {
            format!("({}).size.toLong()", emit_kt_expr(&b.expr, None, ctx, locals)?)
        }
        ("bytesGet", [b, i]) => format!(
            "({})[salCheckSigned(({}), 0L, Int.MAX_VALUE.toLong()).toInt()].toUByte()",
            emit_kt_expr(&b.expr, None, ctx, locals)?,
            emit_kt_expr(&i.expr, Some(&i64_ty), ctx, locals)?
        ),
        _ => return Ok(None),
    };
    Ok(Some(rendered))
}

pub fn emit_kt_call(
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    check_call_aliasing(args, TARGET)?;
    if let Some(rec) = ctx.records.get(callee) {
        return emit_kt_ctor(&kt_ident(callee), &rec.fields, args, ctx, locals);
    }
    if let Some(ch_name) = ctx.variants.get(callee)
        && let Some(choice) = ctx.choices.get(ch_name)
        && let Some(variant) = choice.variants.iter().find(|v| v.name == callee)
    {
        let qual = format!("{}.{}", kt_ident(ch_name), kt_ident(callee));
        return emit_kt_ctor(&qual, &variant.fields, args, ctx, locals);
    }
    if let Some(sig) = ctx.functions.get(callee) {
        let mut rendered = Vec::with_capacity(args.len());
        for (idx, a) in args.iter().enumerate() {
            let p_ty = sig.params.get(idx).map(|p| &p.ty);
            let is_edit = a.mode == ParamMode::Edit
                || sig.params.get(idx).is_some_and(|p| p.mode == ParamMode::Edit);
            let raw = emit_kt_expr(&a.expr, p_ty, ctx, locals)?;
            let val = match (is_edit, p_ty) {
                (false, Some(ty)) => kt_copy_if_record(&a.expr, ty, raw, ctx),
                _ => raw,
            };
            rendered.push(val);
        }
        return Ok(format!("{}({})", kt_ident(callee), rendered.join(", ")));
    }
    if let Some(b) = emit_kt_builtin(callee, args, ctx, locals)? {
        return Ok(b);
    }
    Err(unsupported(TARGET, format!("call to `{callee}`")))
}
