use super::rust_expr::{RsFnState, TARGET, emit_rs_expr, emit_rs_place, rs_type};
use super::rust_runtime::{RsUses, rs_int_info};
use super::super::{
    CastKind, EmitContext, EmitError, check_call_aliasing, classify_cast, parse_decimal_lit,
    resolve_ctor_field, try_parse_decimal_expr, unsupported,
};
use sal_core::ast::{CallArg, Expr, Field, ParamMode, TypeExpr};
use sal_core::numeric::IntWidth;

pub fn rs_ident(name: &str) -> String {
    match name {
        "Self" => "SalSelf".to_string(),
        "as" | "async" | "await" | "break" | "const" | "continue" | "crate" | "dyn" | "else"
        | "enum" | "extern" | "false" | "fn" | "for" | "gen" | "if" | "impl" | "in" | "let"
        | "loop" | "match" | "mod" | "move" | "mut" | "pub" | "ref" | "return" | "self"
        | "static" | "struct" | "super" | "trait" | "true" | "type" | "unsafe" | "use"
        | "where" | "while" | "abstract" | "become" | "box" | "do" | "final" | "macro"
        | "override" | "priv" | "try" | "typeof" | "unsized" | "virtual" | "yield" => {
            format!("sal_{name}")
        }
        _ => name.to_string(),
    }
}

pub fn rs_int_lit_typed(n: i128, width: Option<IntWidth>) -> Result<String, EmitError> {
    if let Some(w) = width {
        if !w.in_range(n) {
            return Err(unsupported(TARGET, format!("integer literal `{n}` out of `{w:?}` range")));
        }
        let (rt, _) = rs_int_info(w);
        return Ok(match (w, n) {
            (IntWidth::Int8, -128) => "i8::MIN".to_string(),
            (IntWidth::Int16, -32_768) => "i16::MIN".to_string(),
            (IntWidth::Int32, -2_147_483_648) => "i32::MIN".to_string(),
            (IntWidth::Int64, -9_223_372_036_854_775_808) => "i64::MIN".to_string(),
            (_, v) if v < 0 => format!("({v}_{rt})"),
            (_, v) => format!("{v}_{rt}"),
        });
    }
    if n == i128::from(i64::MIN) {
        Ok("i64::MIN".to_string())
    } else if !(i128::from(i64::MIN)..=i128::from(u64::MAX)).contains(&n) {
        Err(unsupported(TARGET, format!("integer literal `{n}` out of 64-bit range")))
    } else {
        Ok(n.to_string())
    }
}

pub fn rs_decimal_lit(raw: &str, neg: bool, uses: &mut RsUses) -> Result<String, EmitError> {
    let dec = parse_decimal_lit(raw, neg, TARGET)?;
    uses.uses_decimal = true;
    Ok(format!("SalDecimal {{ mantissa: {}_i128, scale: {}_u8 }}", dec.mantissa(), dec.scale()))
}

fn emit_rs_dec_builtin(
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Option<Result<String, EmitError>> {
    let dec_ty = TypeExpr::named("Decimal");
    let int_ty = TypeExpr::named("Int");
    let res = match (callee, args.len()) {
        ("decimalFromInt", 1) => {
            uses.uses_decimal = true;
            emit_rs_expr(&args[0].expr, Some(&int_ty), ctx, st, uses)
                .map(|a| format!("SalDecimal::from_int({a})"))
        }
        ("decimalFromScaled", 2) => {
            uses.uses_decimal = true;
            emit_rs_expr(&args[0].expr, Some(&int_ty), ctx, st, uses).and_then(|m| {
                emit_rs_expr(&args[1].expr, Some(&int_ty), ctx, st, uses)
                    .map(|s| format!("SalDecimal::from_scaled({m}, {s})"))
            })
        }
        ("decimalAdd" | "decimalSub" | "decimalMul" | "decimalEquals" | "decimalLessThan", 2) => {
            uses.uses_decimal = true;
            emit_rs_expr(&args[0].expr, Some(&dec_ty), ctx, st, uses).and_then(|a| {
                emit_rs_expr(&args[1].expr, Some(&dec_ty), ctx, st, uses).map(|b| match callee {
                    "decimalAdd" => format!("({a}).add({b})"),
                    "decimalSub" => format!("({a}).sub({b})"),
                    "decimalMul" => format!("({a}).mul({b})"),
                    "decimalEquals" => format!("({a} == {b})"),
                    _ => format!("({a} < {b})"),
                })
            })
        }
        ("decimalMantissa" | "decimalScale", 1) => {
            uses.uses_decimal = true;
            emit_rs_expr(&args[0].expr, Some(&dec_ty), ctx, st, uses).map(|d| {
                if callee == "decimalMantissa" {
                    format!("({d}).mantissa_i64()")
                } else {
                    format!("({d}).scale_i64()")
                }
            })
        }
        _ => return None,
    };
    Some(res)
}

fn emit_rs_ctor_fields(
    args: &[CallArg],
    fields: &[Field],
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    let mut rendered = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let field = resolve_ctor_field(a, idx, fields);
        let v = emit_rs_expr(&a.expr, field.map(|f| &f.ty), ctx, st, uses)?;
        rendered.push(match field {
            Some(f) => format!("{}: {v}", rs_ident(&f.name)),
            None => v,
        });
    }
    Ok(rendered.join(", "))
}

pub fn emit_rs_call(
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    check_call_aliasing(args, TARGET)?;
    if callee == "arrayLength" && args.len() == 1 {
        let arr_ty = ctx
            .infer_expr_type(&args[0].expr, &st.locals)
            .ok_or_else(|| unsupported(TARGET, "arrayLength on unknown type"))?;
        if matches!(ctx.resolve_base(&arr_ty), TypeExpr::Array { .. }) {
            return Ok(format!("({}.len() as i64)", emit_rs_place(&args[0].expr, ctx, st, uses)?));
        }
        return Err(unsupported(TARGET, "arrayLength on non-Array"));
    }
    if callee == "arrayGet" && args.len() == 2 {
        let arr_ty = ctx
            .infer_expr_type(&args[0].expr, &st.locals)
            .ok_or_else(|| unsupported(TARGET, "arrayGet on unknown type"))?;
        if matches!(ctx.resolve_base(&arr_ty), TypeExpr::Array { .. }) {
            let arr = emit_rs_place(&args[0].expr, ctx, st, uses)?;
            let idx = emit_rs_expr(&args[1].expr, Some(&TypeExpr::named("Int")), ctx, st, uses)?;
            return Ok(format!("{arr}[({idx}) as usize]"));
        }
        return Err(unsupported(TARGET, "arrayGet on non-Array"));
    }
    if let Some(res) = emit_rs_dec_builtin(callee, args, ctx, st, uses) {
        return res;
    }
    if let Some(rec) = ctx.records.get(callee) {
        let body = emit_rs_ctor_fields(args, &rec.fields, ctx, st, uses)?;
        return Ok(format!("{} {{ {body} }}", rs_ident(callee)));
    }
    if let Some(choice) = ctx.variants.get(callee)
        && let Some(ch) = ctx.choices.get(choice)
        && let Some(variant) = ch.variants.iter().find(|v| v.name == callee)
    {
        let rc = rs_ident(choice);
        let rv = rs_ident(callee);
        if variant.fields.is_empty() {
            return Ok(format!("{rc}::{rv}"));
        }
        let body = emit_rs_ctor_fields(args, &variant.fields, ctx, st, uses)?;
        return Ok(format!("{rc}::{rv} {{ {body} }}"));
    }
    let Some(sig) = ctx.functions.get(callee) else {
        return Err(unsupported(TARGET, format!("call to `{callee}`")));
    };
    let mut rendered = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let param = sig.params.get(idx);
        let needs_read_ref =
            param.is_some_and(|p| p.mode == ParamMode::Read && ctx.is_record_type(&p.ty));
        let already_ref = matches!(
            &a.expr,
            Expr::Var(n, _) if st.scalar_muts.contains(n.as_str()) || st.ref_records.contains(n.as_str())
        );
        if (a.mode == ParamMode::Edit || needs_read_ref)
            && already_ref
            && let Expr::Var(n, _) = &a.expr
        {
            rendered.push(rs_ident(n));
            continue;
        }
        if a.mode == ParamMode::Edit {
            let place = emit_rs_place(&a.expr, ctx, st, uses)?;
            rendered.push(format!("&mut {place}"));
        } else if needs_read_ref {
            let arg_s = if matches!(a.expr, Expr::Var(_, _) | Expr::FieldAccess { .. }) {
                emit_rs_place(&a.expr, ctx, st, uses)?
            } else {
                emit_rs_expr(&a.expr, param.map(|p| &p.ty), ctx, st, uses)?
            };
            rendered.push(format!("&({arg_s})"));
        } else {
            rendered.push(emit_rs_expr(&a.expr, param.map(|p| &p.ty), ctx, st, uses)?);
        }
    }
    Ok(format!("{}({})", rs_ident(callee), rendered.join(", ")))
}

pub fn emit_rs_cast(
    expr: &Expr,
    ty: &TypeExpr,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    if ctx.is_decimal(ty)
        && let Some(dec) = try_parse_decimal_expr(expr, TARGET)?
    {
        uses.uses_decimal = true;
        return Ok(format!(
            "SalDecimal {{ mantissa: {}_i128, scale: {}_u8 }}",
            dec.mantissa(),
            dec.scale()
        ));
    }
    let dst_rs = rs_type(ty, ctx, uses)?;
    match classify_cast(expr, ty, ctx, &st.locals) {
        CastKind::Identity => {
            let inner = emit_rs_expr(expr, None, ctx, st, uses)?;
            if matches!(expr, Expr::IntLit(_, _) | Expr::Unary { .. }) {
                return Ok(format!("(({inner}) as {dst_rs})"));
            }
            return Ok(inner);
        }
        CastKind::IntWiden { .. } | CastKind::FloatWiden => {
            return Ok(format!("(({}) as {dst_rs})", emit_rs_expr(expr, None, ctx, st, uses)?));
        }
        CastKind::Unsupported => {}
    }
    let src_ty = ctx
        .infer_expr_type(expr, &st.locals)
        .ok_or_else(|| unsupported(TARGET, format!("cast to `{ty}`")))?;
    let (TypeExpr::Named(sn), TypeExpr::Named(dn)) =
        (ctx.resolve_base(&src_ty), ctx.resolve_base(ty))
    else {
        return Err(unsupported(TARGET, format!("cast to `{ty}`")));
    };
    let inner = emit_rs_expr(expr, Some(&src_ty), ctx, st, uses)?;
    match (IntWidth::from_type_name(sn), IntWidth::from_type_name(dn), sn.as_str(), dn.as_str()) {
        (Some(_), Some(dw), _, _) => {
            uses.uses_narrow = true;
            let (dt, _) = rs_int_info(dw);
            Ok(format!("sal_narrow::<_, {dt}>({inner})"))
        }
        (None, Some(dw), "Float32" | "Float64" | "Float", _) => {
            let is_f32 = sn == "Float32";
            uses.float_to_int.insert((is_f32, dw));
            let ft = if is_f32 { "f32" } else { "f64" };
            let (dt, _) = rs_int_info(dw);
            Ok(format!("sal_{ft}_to_{dt}({inner})"))
        }
        (Some(_), None, _, "Float32" | "Float64" | "Float")
        | (None, None, "Float64" | "Float", "Float32") => Ok(format!("(({inner}) as {dst_rs})")),
        (Some(sw), None, _, "Decimal") => {
            uses.uses_decimal = true;
            if sw.is_signed() {
                Ok(format!("SalDecimal::from_int(({inner}) as i64)"))
            } else {
                Ok(format!("SalDecimal::from_u64(({inner}) as u64)"))
            }
        }
        (None, None, "Float32" | "Float64" | "Float", "Decimal") => {
            uses.uses_decimal = true;
            Ok(format!("SalDecimal::from_f64(({inner}) as f64)"))
        }
        (None, Some(dw), "Decimal", _) => {
            uses.uses_decimal = true;
            let (dt, signed) = rs_int_info(dw);
            if dw == IntWidth::Int64 {
                Ok(format!("({inner}).to_i64()"))
            } else if dw == IntWidth::UInt64 {
                Ok(format!("({inner}).to_u64()"))
            } else if signed {
                uses.uses_narrow = true;
                Ok(format!("sal_narrow::<i64, {dt}>(({inner}).to_i64())"))
            } else {
                uses.uses_narrow = true;
                Ok(format!("sal_narrow::<u64, {dt}>(({inner}).to_u64())"))
            }
        }
        (None, None, "Decimal", "Float32" | "Float64" | "Float") => {
            uses.uses_decimal = true;
            if dn == "Float32" {
                Ok(format!("(({inner}).to_f64() as f32)"))
            } else {
                Ok(format!("({inner}).to_f64()"))
            }
        }
        _ => Err(unsupported(TARGET, format!("cast to `{ty}`"))),
    }
}

#[cfg(test)]
mod tests {
    use super::rs_ident;
    use crate::{EmitTarget, emit_module};
    use sal_core::{check_module, parse_module};
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    #[test]
    fn rust_2024_keywords_escape_and_compile_under_rustc() {
        assert_eq!(rs_ident("add"), "add");
        assert_eq!(rs_ident("sal_res"), "sal_res");
        assert_eq!(rs_ident("Self"), "SalSelf");
        for kw in ["as", "break", "continue", "do", "else", "extern", "false", "for", "if", "let", "match", "mut", "return", "true", "try", "type", "while"] {
            assert_eq!(rs_ident(kw), format!("sal_{kw}"));
        }
        let kws = [
            "static", "const", "self", "impl", "trait", "pub", "ref", "move", "loop", "yield",
            "typeof", "in", "super", "crate", "async", "await", "dyn", "enum", "fn", "gen",
            "mod", "struct", "unsafe", "use", "where", "abstract", "become", "box", "final",
            "macro", "override", "priv", "unsized", "virtual",
        ];
        let mut combined = String::from("record Self\n  self: Int32\n  super: Int32\n  crate: Int32\nend\n");
        for (i, kw) in kws.iter().enumerate() {
            assert_eq!(rs_ident(kw), format!("sal_{kw}"));
            let src = format!(
                "record KwBox{i}\n  {kw}: Int32\nend\n\
                 choice KwChoice{i}\n  Empty{i}\n  Wrap{i}({kw}: Int32)\nend\n\
                 function fn_{i}(edit {kw}: KwBox{i}, x: Int32) returns Int32\n  effects none\ndo\n\
                   {kw}.{kw} = {kw}.{kw} + x\n  return {kw}.{kw}\nend\n\
                 function probe_{i}({kw}: Int32) returns Int32\n  effects none\ndo\n\
                   let mut b: KwBox{i} = KwBox{i}({kw}: {kw})\n\
                   let c: KwChoice{i} = Wrap{i}({kw}: {kw})\n\
                   match c\n    case Wrap{i}({kw})\n      return fn_{i}(edit b, {kw})\n    case Empty{i}\n      return 0\n  end\nend\n"
            );
            combined.push_str(&src);
        }
        combined.push_str(
            "function static(x: Self) returns Int32\n  effects none\ndo\n  return x.self + x.super + x.crate\nend\n\
             function callSelf(x: Int32) returns Int32\n  effects none\ndo\n  return static(Self(self: x, super: x, crate: x))\nend\n"
        );
        let parsed = parse_module(&combined);
        assert!(parsed.is_ok(), "parse failed: {parsed:?}");
        let Ok(module) = parsed else { return };
        assert!(check_module(&module).is_ok(), "check failed");
        let emitted = emit_module(&module, EmitTarget::Rust);
        assert!(emitted.is_ok(), "emit Rust failed");
        let Ok(emitted) = emitted else { return };
        let rmeta = std::env::temp_dir().join(format!("sal_rs_kw_{}.rmeta", std::process::id()));
        if let Ok(mut child) = Command::new("rustc")
            .args(["--crate-type", "lib", "--edition", "2024", "-D", "warnings", "--crate-name", "sal_kw_test", "--emit=metadata", "-"])
            .arg("-o")
            .arg(&rmeta)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
        {
            if let Some(mut stdin) = child.stdin.take() {
                assert!(stdin.write_all(emitted.as_bytes()).is_ok());
            }
            if let Ok(out) = child.wait_with_output() {
                let _ = std::fs::remove_file(&rmeta);
                assert!(
                    out.status.success(),
                    "rustc failed:\n{}\n--- emitted ---\n{emitted}",
                    String::from_utf8_lossy(&out.stderr),
                );
            }
        }
    }
}
