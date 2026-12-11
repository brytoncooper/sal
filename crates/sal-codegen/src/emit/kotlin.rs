use std::fmt::Write as _;

#[path = "kotlin_call.rs"]
mod kotlin_call;

#[path = "kotlin_expr.rs"]
mod kotlin_expr;

#[path = "kotlin_rt.rs"]
mod kotlin_rt;

use super::contracts::{lower_fn_contracts, stmts_always_returns};
use super::{EmitContext, EmitError, unsupported};
use sal_core::ast::{
    ChoiceDecl, Expr, FnDecl, Item, MatchArm, ParamMode, Pattern, RecordDecl, Stmt, TypeExpr,
};
use std::collections::{BTreeMap, BTreeSet};

pub const TARGET: &str = "kotlin";

pub fn kt_ident(name: &str) -> String {
    match name {
        "as" | "break" | "class" | "continue" | "do" | "else" | "false" | "for" | "fun"
        | "if" | "in" | "interface" | "is" | "null" | "object" | "package" | "return" | "super"
        | "this" | "throw" | "true" | "try" | "typealias" | "typeof" | "val" | "var" | "when"
        | "while" => format!("`{name}`"),
        _ => name.to_string(),
    }
}

pub struct KtFnCtx<'a> {
    pub ctx: &'a EmitContext,
    pub fn_ret: &'a TypeExpr,
    pub locals: BTreeMap<String, TypeExpr>,
    pub edit_records: BTreeSet<String>,
    pub ensures: &'a [Expr],
    pub result_name: &'a str,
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
                Ok(kt_ident(other))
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
    let scr_ty = fc.ctx.infer_expr_type(scrutinee, &fc.locals);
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
                let scr_t = scr_ty
                    .as_ref()
                    .ok_or_else(|| unsupported(TARGET, format!("unknown variant `{name}`")))?;
                let (choice, variant) = fc.ctx.resolve_variant_pattern(scr_t, name, TARGET)?;
                let _ = writeln!(
                    out,
                    "{pad}    is {}.{} -> {{",
                    kt_ident(&choice.name),
                    kt_ident(name)
                );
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
                            let fname = kt_ident(&f.name);
                            let rhs = if fc.ctx.is_record_type(&f.ty) {
                                format!("{tmp}.{fname}.deepCopy()")
                            } else {
                                format!("{tmp}.{fname}")
                            };
                            let _ = writeln!(out, "{pad}        val {}: {fty} = {rhs}", kt_ident(b));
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
                    let inferred = fc.ctx.infer_expr_type(value, &fc.locals)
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
                let _ = writeln!(out, "{pad}{kw} {}: {kty} = {rhs}", kt_ident(name));
                fc.locals.insert(name.clone(), var_ty);
                fc.edit_records.remove(name.as_str());
            }
        }
        Stmt::Assign { target, value, .. } => {
            let tgt_ty = fc.ctx.infer_expr_type(target, &fc.locals);
            let raw = kotlin_expr::emit_kt_expr(value, tgt_ty.as_ref(), fc.ctx, &fc.locals)?;
            if let Expr::Var(v, _) = target
                && fc.edit_records.contains(v.as_str())
            {
                let _ = writeln!(out, "{pad}{}.assignFrom({raw})", kt_ident(v));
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
        Stmt::Return { value, .. } => {
            kotlin_rt::emit_kt_return(out, value.as_ref(), indent, fc)?;
        }
        Stmt::Expr { expr, .. } => {
            let v = kotlin_expr::emit_kt_expr(expr, None, fc.ctx, &fc.locals)?;
            let _ = writeln!(out, "{pad}{v}");
        }
    }
    Ok(())
}

pub fn emit_kt_fn(out: &mut String, f: &FnDecl, ctx: &EmitContext) -> Result<(), EmitError> {
    // @sace-calls lower_fn_contracts
    // @sace-calls stmts_always_returns
    let lc = lower_fn_contracts(f, "sal_old_", "sal_res");
    let mut fc = KtFnCtx {
        ctx,
        fn_ret: &f.sig.ret,
        locals: BTreeMap::new(),
        edit_records: BTreeSet::new(),
        ensures: &lc.ensures,
        result_name: &lc.result_name,
        match_seq: 0,
    };
    let mut params = Vec::with_capacity(f.sig.params.len());
    for p in &f.sig.params {
        if p.mode == ParamMode::Edit {
            fc.edit_records.insert(p.name.clone());
        }
        let pt = kt_type(&p.ty, ctx)?;
        fc.locals.insert(p.name.clone(), p.ty.clone());
        params.push(format!("{}: {pt}", kt_ident(&p.name)));
    }
    let ret = kt_type(&f.sig.ret, ctx)?;
    let _ = writeln!(
        out,
        "fun {}({}): {ret} {{",
        kt_ident(&f.sig.name),
        params.join(", ")
    );
    if !lc.requires.is_empty() || !lc.old_bindings.is_empty() {
        kotlin_rt::emit_kt_entry_contracts(out, &lc, &mut fc)?;
    }
    for s in &f.body {
        emit_kt_stmt(out, s, 4, &mut fc)?;
    }
    if matches!(ctx.resolve_base(&f.sig.ret), TypeExpr::Named(n) if n == "Unit")
        && !lc.ensures.is_empty()
        && !stmts_always_returns(&f.body)
    {
        kotlin_rt::emit_kt_ensures_checks(out, &lc.ensures, 4, ctx, &fc.locals)?;
    }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit_kt_record(out: &mut String, r: &RecordDecl, ctx: &EmitContext) -> Result<(), EmitError> {
    let rname = kt_ident(&r.name);
    let mut fields = Vec::with_capacity(r.fields.len());
    let mut nested = Vec::new();
    let mut assigns = Vec::with_capacity(r.fields.len());
    for f in &r.fields {
        let ft = kt_type(&f.ty, ctx)?;
        let fname = kt_ident(&f.name);
        fields.push(format!("    var {fname}: {ft}"));
        if ctx.is_record_type(&f.ty) {
            nested.push(format!("{fname} = {fname}.deepCopy()"));
            assigns.push(format!("        this.{fname} = src.{fname}.deepCopy()"));
        } else {
            assigns.push(format!("        this.{fname} = src.{fname}"));
        }
    }
    if fields.is_empty() {
        let _ = writeln!(
            out,
            "class {rname} {{\n    fun deepCopy(): {rname} = {rname}()\n    fun assignFrom(src: {rname}) {{ if (src === this) return }}\n}}\n",
        );
    } else {
        let _ = writeln!(
            out,
            "data class {rname}(\n{}\n) {{\n    fun deepCopy(): {rname} = copy({})\n    fun assignFrom(src: {rname}) {{\n        if (src === this) return\n{}\n    }}\n}}\n",
            fields.join(",\n"),
            nested.join(", "),
            assigns.join("\n")
        );
    }
    Ok(())
}

pub fn emit_kt_choice(out: &mut String, c: &ChoiceDecl, ctx: &EmitContext) -> Result<(), EmitError> {
    let cname = kt_ident(&c.name);
    let _ = writeln!(out, "sealed class {cname} {{");
    for v in &c.variants {
        let vname = kt_ident(&v.name);
        if v.fields.is_empty() {
            let _ = writeln!(out, "    data object {vname} : {cname}()");
        } else {
            let mut fs = Vec::with_capacity(v.fields.len());
            for f in &v.fields {
                fs.push(format!("val {}: {}", kt_ident(&f.name), kt_type(&f.ty, ctx)?));
            }
            let _ = writeln!(out, "    data class {vname}({}) : {cname}()", fs.join(", "));
        }
    }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit(items: &[&Item], ctx: &EmitContext) -> Result<String, EmitError> {
    // Check parameter modes before a caller can report a secondary alias error.
    for sig in ctx.functions.values() {
        for p in &sig.params {
            if p.mode == ParamMode::Edit && !ctx.is_record_type(&p.ty) {
                return Err(unsupported(TARGET, format!("scalar `edit` parameter `{}`", p.name)));
            }
        }
    }

    let mut out = String::new();
    out.push_str("// Generated by SAL Stage 0 — Kotlin checked executable source\n\n");
    let has_fn = items.iter().copied().any(|i| matches!(i, Item::Fn(_)));
    let uses_dec = kotlin_rt::kt_module_needs_dec(items, ctx);
    if uses_dec {
        out.push_str("import java.math.BigDecimal\nimport java.math.BigInteger\nimport java.math.RoundingMode\n\n");
    }
    if has_fn {
        kotlin_rt::emit_kt_arith_rt(&mut out);
        if uses_dec {
            kotlin_rt::emit_kt_decimal_rt(&mut out);
        }
    }
    for &item in items {
        match item {
            Item::Unit(u) => {
                let _ = writeln!(out, "typealias {} = {}\n", kt_ident(&u.name), kt_type(&u.base, ctx)?);
            }
            Item::Record(r) => emit_kt_record(&mut out, r, ctx)?,
            Item::Choice(c) => emit_kt_choice(&mut out, c, ctx)?,
            Item::Fn(f) => emit_kt_fn(&mut out, f, ctx)?,
            Item::ExternFn(sig) => {
                let mut params = Vec::with_capacity(sig.params.len());
                for p in &sig.params {
                    params.push(format!("{}: {}", kt_ident(&p.name), kt_type(&p.ty, ctx)?));
                }
                let ret = kt_type(&sig.ret, ctx)?;
                let _ = writeln!(
                    out,
                    "external fun {}({}): {ret}\n",
                    kt_ident(&sig.name),
                    params.join(", ")
                );
            }
            Item::Interface(i) => {
                return Err(unsupported(TARGET, format!("interface `{}`", i.name)));
            }
        }
    }
    Ok(out)
}
