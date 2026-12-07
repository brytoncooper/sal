#[path = "kotlin_call.rs"]
mod kotlin_call;

#[path = "kotlin_expr.rs"]
mod kotlin_expr;

#[path = "kotlin_rt.rs"]
mod kotlin_rt;

use super::{EmitContext, EmitError, check_not_must, unsupported};
use sal_core::ast::{
    ChoiceDecl, Expr, FnDecl, Item, MatchArm, Module, ParamMode, Pattern, RecordDecl, Stmt,
    TypeExpr,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub const TARGET: &str = "kotlin";

pub struct KtFnCtx<'a> {
    pub ctx: &'a EmitContext,
    pub fn_ret: &'a TypeExpr,
    pub locals: BTreeMap<String, TypeExpr>,
    pub edit_records: BTreeSet<String>,
    pub match_seq: usize,
}

pub fn kt_type(ty: &TypeExpr, ctx: &EmitContext) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Int64" => Ok("Long".to_string()),
            "UInt64" => Ok("ULong".to_string()),
            "Int32" => Ok("Int".to_string()),
            "UInt32" => Ok("UInt".to_string()),
            "Int16" => Ok("Short".to_string()),
            "UInt16" => Ok("UShort".to_string()),
            "Int8" => Ok("Byte".to_string()),
            "UInt8" => Ok("UByte".to_string()),
            "Float" | "Float64" => Ok("Double".to_string()),
            "Float32" => Ok("Float".to_string()),
            "Decimal" => Ok("BigDecimal".to_string()),
            "Bytes" => Ok("ByteArray".to_string()),
            "Bool" => Ok("Boolean".to_string()),
            "Unit" => Ok("Unit".to_string()),
            "String" => Ok("String".to_string()),
            other if ctx.records.contains_key(other) || ctx.choices.contains_key(other) => {
                Ok(other.to_string())
            }
            other => Err(unsupported(TARGET, format!("type `{other}`"))),
        },
        TypeExpr::Generic { name, .. } => {
            Err(unsupported(TARGET, format!("generic type `{name}`")))
        }
        TypeExpr::Array { elem, size } => {
            if *size == 0 {
                return Err(unsupported(TARGET, "zero-length Array"));
            }
            Ok(format!("Array<{}>", kt_type(elem, ctx)?))
        }
    }
}

pub fn emit_kt_if(
    out: &mut String,
    cond: &Expr,
    then_body: &[Stmt],
    else_body: &[Stmt],
    indent: usize,
    is_else_if: bool,
    fc: &mut KtFnCtx<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let c = kotlin_expr::emit_kt_expr(cond, Some(&TypeExpr::named("Bool")), fc.ctx, &fc.locals)?;
    if is_else_if {
        let _ = writeln!(out, "{pad}}} else if ({c}) {{");
    } else {
        let _ = writeln!(out, "{pad}if ({c}) {{");
    }
    let saved = fc.locals.clone();
    let saved_e = fc.edit_records.clone();
    for s in then_body {
        emit_kt_stmt(out, s, indent + 4, fc)?;
    }
    fc.locals = saved.clone();
    fc.edit_records = saved_e.clone();
    if else_body.len() == 1
        && let Stmt::If { cond: ec, then_body: et, else_body: ee, .. } = &else_body[0]
    {
        return emit_kt_if(out, ec, et, ee, indent, true, fc);
    }
    if !else_body.is_empty() {
        let _ = writeln!(out, "{pad}}} else {{");
        for s in else_body {
            emit_kt_stmt(out, s, indent + 4, fc)?;
        }
        fc.locals = saved;
        fc.edit_records = saved_e;
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

pub fn emit_kt_match(
    out: &mut String,
    scrutinee: &Expr,
    arms: &[MatchArm],
    indent: usize,
    fc: &mut KtFnCtx<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let scr_ty = kotlin_expr::resolve_kt_expr_ty(scrutinee, fc.ctx, &fc.locals);
    let scr = kotlin_expr::emit_kt_expr(scrutinee, None, fc.ctx, &fc.locals)?;
    let tmp = format!("__sal_m{}", fc.match_seq);
    fc.match_seq += 1;
    let _ = writeln!(out, "{pad}val {tmp} = {scr}");
    let _ = writeln!(out, "{pad}when ({tmp}) {{");
    for arm in arms {
        let saved = fc.locals.clone();
        let saved_e = fc.edit_records.clone();
        match &arm.pattern {
            Pattern::Wildcard => {
                let _ = writeln!(out, "{pad}    else -> {{");
            }
            Pattern::Bool(b) => {
                let _ = writeln!(out, "{pad}    {b} -> {{");
            }
            Pattern::Int(n) => {
                let lit = kotlin_expr::emit_kt_int_lit(*n, scr_ty.as_ref(), fc.ctx)?;
                let _ = writeln!(out, "{pad}    {lit} -> {{");
            }
            Pattern::Variant { name, bindings } => {
                let ch_name = fc
                    .ctx
                    .variants
                    .get(name)
                    .ok_or_else(|| unsupported(TARGET, format!("unknown variant `{name}`")))?;
                let choice = fc
                    .ctx
                    .choices
                    .get(ch_name)
                    .ok_or_else(|| unsupported(TARGET, format!("unknown choice `{ch_name}`")))?;
                let variant = choice
                    .variants
                    .iter()
                    .find(|v| v.name == *name)
                    .ok_or_else(|| unsupported(TARGET, format!("unknown variant `{name}`")))?;
                let _ = writeln!(out, "{pad}    is {ch_name}.{name} -> {{");
                if !bindings.is_empty() {
                    if bindings.len() != variant.fields.len() {
                        return Err(unsupported(
                            TARGET,
                            format!("variant `{name}` pattern arity mismatch"),
                        ));
                    }
                    for (b, f) in bindings.iter().zip(&variant.fields) {
                        if b != "_" {
                            let fty = kt_type(&f.ty, fc.ctx)?;
                            let rhs = if fc.ctx.is_record_type(&f.ty) {
                                format!("{tmp}.{}.deepCopy()", f.name)
                            } else {
                                format!("{tmp}.{}", f.name)
                            };
                            let _ = writeln!(out, "{pad}        val {b}: {fty} = {rhs}");
                            fc.locals.insert(b.clone(), f.ty.clone());
                            fc.edit_records.remove(b.as_str());
                        }
                    }
                }
            }
        }
        for s in &arm.body {
            emit_kt_stmt(out, s, indent + 8, fc)?;
        }
        let _ = writeln!(out, "{pad}    }}");
        fc.locals = saved;
        fc.edit_records = saved_e;
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

pub fn emit_kt_stmt(
    out: &mut String,
    stmt: &Stmt,
    indent: usize,
    fc: &mut KtFnCtx<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        Stmt::Let { mutable, name, ty, value, .. } => {
            let (var_ty, raw) = match ty {
                Some(t) => {
                    let _ = kt_type(t, fc.ctx)?;
                    let r = kotlin_expr::emit_kt_expr(value, Some(t), fc.ctx, &fc.locals)?;
                    (t.clone(), r)
                }
                None => {
                    let r = kotlin_expr::emit_kt_expr(value, None, fc.ctx, &fc.locals)?;
                    let inferred = kotlin_expr::resolve_kt_expr_ty(value, fc.ctx, &fc.locals)
                        .ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?;
                    let _ = kt_type(&inferred, fc.ctx)?;
                    (inferred, r)
                }
            };
            let rhs = kotlin_call::kt_copy_if_record(value, &var_ty, raw, fc.ctx);
            if name == "_" {
                let _ = writeln!(out, "{pad}{rhs}");
            } else {
                let kw = if *mutable { "var" } else { "val" };
                let kty = kt_type(&var_ty, fc.ctx)?;
                let _ = writeln!(out, "{pad}{kw} {name}: {kty} = {rhs}");
                fc.locals.insert(name.clone(), var_ty);
                fc.edit_records.remove(name.as_str());
            }
        }
        Stmt::Assign { target, value, .. } => {
            let tgt_ty = kotlin_expr::resolve_kt_expr_ty(target, fc.ctx, &fc.locals);
            let raw = kotlin_expr::emit_kt_expr(value, tgt_ty.as_ref(), fc.ctx, &fc.locals)?;
            if let Expr::Var(v, _) = target
                && fc.edit_records.contains(v.as_str())
            {
                let _ = writeln!(out, "{pad}{v}.assignFrom({raw})");
            } else {
                let lhs = kotlin_expr::emit_kt_expr(target, None, fc.ctx, &fc.locals)?;
                let rhs = match tgt_ty.as_ref() {
                    Some(ty) => kotlin_call::kt_copy_if_record(value, ty, raw, fc.ctx),
                    None => raw,
                };
                let _ = writeln!(out, "{pad}{lhs} = {rhs}");
            }
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            emit_kt_if(out, cond, then_body, else_body, indent, false, fc)?;
        }
        Stmt::While { cond, body, .. } => {
            let c = kotlin_expr::emit_kt_expr(cond, Some(&TypeExpr::named("Bool")), fc.ctx, &fc.locals)?;
            let _ = writeln!(out, "{pad}while ({c}) {{");
            let saved = fc.locals.clone();
            let saved_e = fc.edit_records.clone();
            for s in body {
                emit_kt_stmt(out, s, indent + 4, fc)?;
            }
            fc.locals = saved;
            fc.edit_records = saved_e;
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::Match { scrutinee, arms, .. } => emit_kt_match(out, scrutinee, arms, indent, fc)?,
        Stmt::Return { value, .. } => match value {
            Some(e) => {
                let raw = kotlin_expr::emit_kt_expr(e, Some(fc.fn_ret), fc.ctx, &fc.locals)?;
                let v = kotlin_call::kt_copy_if_record(e, fc.fn_ret, raw, fc.ctx);
                if matches!(fc.ctx.resolve_base(fc.fn_ret), TypeExpr::Named(n) if n == "Unit") {
                    if v != "Unit" {
                        let _ = writeln!(out, "{pad}{v}");
                    }
                    let _ = writeln!(out, "{pad}return");
                } else {
                    let _ = writeln!(out, "{pad}return {v}");
                }
            }
            None => {
                let _ = writeln!(out, "{pad}return");
            }
        },
        Stmt::Expr { expr, .. } => {
            let v = kotlin_expr::emit_kt_expr(expr, None, fc.ctx, &fc.locals)?;
            let _ = writeln!(out, "{pad}{v}");
        }
    }
    Ok(())
}

pub fn emit_kt_fn(out: &mut String, f: &FnDecl, ctx: &EmitContext) -> Result<(), EmitError> {
    let mut fc = KtFnCtx {
        ctx,
        fn_ret: &f.sig.ret,
        locals: BTreeMap::new(),
        edit_records: BTreeSet::new(),
        match_seq: 0,
    };
    let mut params = Vec::with_capacity(f.sig.params.len());
    for p in &f.sig.params {
        if p.mode == ParamMode::Edit {
            if !ctx.is_record_type(&p.ty) {
                return Err(unsupported(TARGET, format!("scalar `edit` parameter `{}`", p.name)));
            }
            fc.edit_records.insert(p.name.clone());
        }
        let pt = kt_type(&p.ty, ctx)?;
        fc.locals.insert(p.name.clone(), p.ty.clone());
        params.push(format!("{}: {pt}", p.name));
    }
    let ret = kt_type(&f.sig.ret, ctx)?;
    let _ = writeln!(out, "fun {}({}): {ret} {{", f.sig.name, params.join(", "));
    for s in &f.body {
        emit_kt_stmt(out, s, 4, &mut fc)?;
    }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit_kt_record(out: &mut String, r: &RecordDecl, ctx: &EmitContext) -> Result<(), EmitError> {
    check_not_must(r, TARGET)?;
    let mut fields = Vec::with_capacity(r.fields.len());
    let mut nested = Vec::new();
    let mut assigns = Vec::with_capacity(r.fields.len());
    for f in &r.fields {
        let ft = kt_type(&f.ty, ctx)?;
        fields.push(format!("    var {}: {ft}", f.name));
        if ctx.is_record_type(&f.ty) {
            nested.push(format!("{} = {}.deepCopy()", f.name, f.name));
            assigns.push(format!("        this.{} = src.{}.deepCopy()", f.name, f.name));
        } else {
            assigns.push(format!("        this.{} = src.{}", f.name, f.name));
        }
    }
    if fields.is_empty() {
        let _ = writeln!(
            out,
            "class {} {{\n    fun deepCopy(): {} = {}()\n    fun assignFrom(src: {}) {{ if (src === this) return }}\n}}\n",
            r.name, r.name, r.name, r.name
        );
    } else {
        let _ = writeln!(
            out,
            "data class {}(\n{}\n) {{\n    fun deepCopy(): {} = copy({})\n    fun assignFrom(src: {}) {{\n        if (src === this) return\n{}\n    }}\n}}\n",
            r.name,
            fields.join(",\n"),
            r.name,
            nested.join(", "),
            r.name,
            assigns.join("\n")
        );
    }
    Ok(())
}

pub fn emit_kt_choice(out: &mut String, c: &ChoiceDecl, ctx: &EmitContext) -> Result<(), EmitError> {
    let _ = writeln!(out, "sealed class {} {{", c.name);
    for v in &c.variants {
        if v.fields.is_empty() {
            let _ = writeln!(out, "    data object {} : {}()", v.name, c.name);
        } else {
            let mut fs = Vec::with_capacity(v.fields.len());
            for f in &v.fields {
                fs.push(format!("val {}: {}", f.name, kt_type(&f.ty, ctx)?));
            }
            let _ = writeln!(out, "    data class {}({}) : {}()", v.name, fs.join(", "), c.name);
        }
    }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit(module: &Module, ctx: &EmitContext) -> Result<String, EmitError> {
    let mut out = String::new();
    out.push_str("// Generated by SAL Stage 0 — Kotlin checked executable source\n\n");
    let has_fn = module.items.iter().any(|i| matches!(i, Item::Fn(_)));
    let uses_dec = kotlin_rt::kt_module_needs_dec(module, ctx);
    if uses_dec {
        out.push_str("import java.math.BigDecimal\nimport java.math.BigInteger\nimport java.math.RoundingMode\n\n");
    }
    if has_fn {
        kotlin_rt::emit_kt_arith_rt(&mut out);
        if uses_dec {
            kotlin_rt::emit_kt_decimal_rt(&mut out);
        }
    }
    for item in &module.items {
        match item {
            Item::Unit(u) => {
                let _ = writeln!(out, "typealias {} = {}\n", u.name, kt_type(&u.base, ctx)?);
            }
            Item::Record(r) => emit_kt_record(&mut out, r, ctx)?,
            Item::Choice(c) => emit_kt_choice(&mut out, c, ctx)?,
            Item::Fn(f) => emit_kt_fn(&mut out, f, ctx)?,
            Item::ExternFn(sig) => {
                let mut params = Vec::with_capacity(sig.params.len());
                for p in &sig.params {
                    if p.mode == ParamMode::Edit && !ctx.is_record_type(&p.ty) {
                        return Err(unsupported(TARGET, format!("scalar `edit` parameter `{}`", p.name)));
                    }
                    params.push(format!("{}: {}", p.name, kt_type(&p.ty, ctx)?));
                }
                let ret = kt_type(&sig.ret, ctx)?;
                let _ = writeln!(out, "external fun {}({}): {ret}\n", sig.name, params.join(", "));
            }
            Item::Interface(i) => {
                return Err(unsupported(TARGET, format!("interface `{}`", i.name)));
            }
        }
    }
    Ok(out)
}
