use super::swift_expr::emit_swift_expr;
use super::{TARGET, swift_ident};
use crate::emit::{EmitContext, EmitError, check_call_aliasing, unsupported};
use sal_core::ast::{CallArg, Field, ParamMode, TypeExpr};
use std::collections::BTreeMap;

pub fn emit_swift_named_ctor(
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
    let has_named = args.iter().any(|a| a.name.is_some());
    let mut rendered = Vec::with_capacity(fields.len());
    for (idx, f) in fields.iter().enumerate() {
        let arg = if has_named {
            args.iter()
                .find(|a| a.name.as_deref() == Some(f.name.as_str()))
                .ok_or_else(|| {
                    unsupported(TARGET, format!("missing field `{}` in `{prefix}`", f.name))
                })?
        } else {
            &args[idx]
        };
        let val = emit_swift_expr(&arg.expr, Some(&f.ty), ctx, locals)?;
        rendered.push(format!("{}: {val}", swift_ident(&f.name)));
    }
    Ok(format!("{prefix}({})", rendered.join(", ")))
}

pub fn emit_swift_builtin_call(
    callee: &str,
    args: &[CallArg],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<Option<String>, EmitError> {
    let dec = TypeExpr::named("Decimal");
    let i64_ty = TypeExpr::named("Int");
    // @sace-calls emit_swift_p111_call
    if let Some(res) = super::swift_p111::emit_swift_p111_call(callee, args, expected, ctx, locals) {
        return res.map(Some);
    }
    let out = match (callee, args) {
        ("arrayLength", [a]) => {
            format!("Int64(({}).count)", emit_swift_expr(&a.expr, None, ctx, locals)?)
        }
        ("decimalFromInt", [v]) => format!(
            "salCheckDec(Decimal(({})))",
            emit_swift_expr(&v.expr, Some(&i64_ty), ctx, locals)?
        ),
        ("decimalFromScaled", [m, s]) => format!(
            "salDecFromScaled(({}), ({}))",
            emit_swift_expr(&m.expr, Some(&i64_ty), ctx, locals)?,
            emit_swift_expr(&s.expr, Some(&i64_ty), ctx, locals)?
        ),
        ("decimalAdd", [a, b]) => format!(
            "salDecAdd(({}), ({}))",
            emit_swift_expr(&a.expr, Some(&dec), ctx, locals)?,
            emit_swift_expr(&b.expr, Some(&dec), ctx, locals)?
        ),
        ("decimalSub", [a, b]) => format!(
            "salDecSub(({}), ({}))",
            emit_swift_expr(&a.expr, Some(&dec), ctx, locals)?,
            emit_swift_expr(&b.expr, Some(&dec), ctx, locals)?
        ),
        ("decimalMul", [a, b]) => format!(
            "salDecMul(({}), ({}))",
            emit_swift_expr(&a.expr, Some(&dec), ctx, locals)?,
            emit_swift_expr(&b.expr, Some(&dec), ctx, locals)?
        ),
        ("decimalEquals", [a, b]) => format!(
            "(({}) == ({}))",
            emit_swift_expr(&a.expr, Some(&dec), ctx, locals)?,
            emit_swift_expr(&b.expr, Some(&dec), ctx, locals)?
        ),
        ("decimalLessThan", [a, b]) => format!(
            "(({}) < ({}))",
            emit_swift_expr(&a.expr, Some(&dec), ctx, locals)?,
            emit_swift_expr(&b.expr, Some(&dec), ctx, locals)?
        ),
        ("decimalMantissa", [v]) => {
            format!("salDecMantissa(({}))", emit_swift_expr(&v.expr, Some(&dec), ctx, locals)?)
        }
        ("decimalScale", [v]) => {
            format!("salDecScale(({}))", emit_swift_expr(&v.expr, Some(&dec), ctx, locals)?)
        }
        ("stringLength", [s]) => {
            format!("Int64(({}).utf8.count)", emit_swift_expr(&s.expr, None, ctx, locals)?)
        }
        ("stringEquals", [a, b]) => format!(
            "(({}) == ({}))",
            emit_swift_expr(&a.expr, None, ctx, locals)?,
            emit_swift_expr(&b.expr, None, ctx, locals)?
        ),
        ("stringConcat", [a, b]) => format!(
            "(({}) + ({}))",
            emit_swift_expr(&a.expr, None, ctx, locals)?,
            emit_swift_expr(&b.expr, None, ctx, locals)?
        ),
        ("bytesLength", [b]) => {
            format!("Int64(({}).count)", emit_swift_expr(&b.expr, None, ctx, locals)?)
        }
        ("bytesGet", [b, i]) => format!(
            "({})[Int(({}))]",
            emit_swift_expr(&b.expr, None, ctx, locals)?,
            emit_swift_expr(&i.expr, Some(&i64_ty), ctx, locals)?
        ),
        _ => return Ok(None),
    };
    Ok(Some(out))
}

pub fn emit_swift_call(
    callee: &str,
    args: &[CallArg],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<String, EmitError> {
    check_call_aliasing(args, TARGET)?;
    if let Some(rec) = ctx.records.get(callee) {
        return emit_swift_named_ctor(&swift_ident(callee), &rec.fields, args, ctx, locals);
    }
    if let Some(choice_name) = ctx.variants.get(callee)
        && let Some(choice) = ctx.choices.get(choice_name)
        && let Some(variant) = choice.variants.iter().find(|v| v.name == callee)
    {
        let prefix = format!("{}.{}", swift_ident(choice_name), swift_ident(callee));
        return emit_swift_named_ctor(&prefix, &variant.fields, args, ctx, locals);
    }
    if let Some(sig) = ctx.functions.get(callee) {
        let mut rendered = Vec::with_capacity(args.len());
        for (idx, a) in args.iter().enumerate() {
            let p_ty = sig.params.get(idx).map(|p| &p.ty);
            let is_edit = a.mode == ParamMode::Edit
                || sig.params.get(idx).is_some_and(|p| p.mode == ParamMode::Edit);
            let val = emit_swift_expr(&a.expr, p_ty, ctx, locals)?;
            rendered.push(if is_edit { format!("&{val}") } else { val });
        }
        return Ok(format!("{}({})", swift_ident(callee), rendered.join(", ")));
    }
    if let Some(b) = emit_swift_builtin_call(callee, args, expected, ctx, locals)? {
        return Ok(b);
    }
    Err(unsupported(TARGET, format!("call to `{callee}`")))
}
