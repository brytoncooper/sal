#[path = "swift_call.rs"]
mod swift_call;

#[path = "swift_expr.rs"]
mod swift_expr;

#[path = "swift_rt.rs"]
mod swift_rt;

use super::{EmitContext, EmitError, check_not_must, module_uses_decimal, unsupported};
use sal_core::ast::{Expr, FnDecl, Item, MatchArm, Module, ParamMode, Pattern, Stmt, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub const TARGET: &str = "swift";

pub struct SwiftFnCtx<'a> {
    pub ctx: &'a EmitContext,
    pub fn_ret: &'a TypeExpr,
    pub locals: BTreeMap<String, TypeExpr>,
    pub tmp_seq: usize,
}

pub fn swift_type(ty: &TypeExpr, ctx: &EmitContext) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Int64" => Ok("Int64".to_string()),
            "Int32" => Ok("Int32".to_string()),
            "Int16" => Ok("Int16".to_string()),
            "Int8" => Ok("Int8".to_string()),
            "UInt64" => Ok("UInt64".to_string()),
            "UInt32" => Ok("UInt32".to_string()),
            "UInt16" => Ok("UInt16".to_string()),
            "UInt8" => Ok("UInt8".to_string()),
            "Float" | "Float64" => Ok("Double".to_string()),
            "Float32" => Ok("Float".to_string()),
            "Decimal" => Ok("Decimal".to_string()),
            "Bytes" => Ok("[UInt8]".to_string()),
            "Bool" => Ok("Bool".to_string()),
            "Unit" => Ok("Void".to_string()),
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
            Ok(format!("[{}]", swift_type(elem, ctx)?))
        }
    }
}

pub fn emit_swift_if(
    out: &mut String,
    cond: &Expr,
    then_body: &[Stmt],
    else_body: &[Stmt],
    indent: usize,
    is_else_if: bool,
    fc: &mut SwiftFnCtx<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let c = swift_expr::emit_swift_expr(cond, Some(&TypeExpr::named("Bool")), fc.ctx, &fc.locals)?;
    if is_else_if {
        let _ = writeln!(out, "{pad}}} else if {c} {{");
    } else {
        let _ = writeln!(out, "{pad}if {c} {{");
    }
    let saved = fc.locals.clone();
    for s in then_body {
        emit_swift_stmt(out, s, indent + 4, fc)?;
    }
    fc.locals = saved.clone();
    if else_body.len() == 1
        && let Stmt::If {
            cond: ec,
            then_body: et,
            else_body: ee,
            ..
        } = &else_body[0]
    {
        return emit_swift_if(out, ec, et, ee, indent, true, fc);
    }
    if !else_body.is_empty() {
        let _ = writeln!(out, "{pad}}} else {{");
        for s in else_body {
            emit_swift_stmt(out, s, indent + 4, fc)?;
        }
        fc.locals = saved;
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

pub fn emit_swift_match(
    out: &mut String,
    scrutinee: &Expr,
    arms: &[MatchArm],
    indent: usize,
    fc: &mut SwiftFnCtx<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let scr_ty = swift_expr::infer_swift_type(scrutinee, fc.ctx, &fc.locals);
    let scr = swift_expr::emit_swift_expr(scrutinee, None, fc.ctx, &fc.locals)?;
    let _ = writeln!(out, "{pad}switch {scr} {{");
    let mut has_wildcard = false;
    let mut covered_variants: BTreeSet<&str> = BTreeSet::new();
    let mut covered_true = false;
    let mut covered_false = false;
    for arm in arms {
        let saved = fc.locals.clone();
        match &arm.pattern {
            Pattern::Wildcard => {
                has_wildcard = true;
                let _ = writeln!(out, "{pad}default:");
            }
            Pattern::Bool(b) => {
                if *b { covered_true = true; } else { covered_false = true; }
                let _ = writeln!(out, "{pad}case {b}:");
            }
            Pattern::Int(n) => {
                let pat = swift_expr::emit_swift_int_lit(*n, scr_ty.as_ref(), fc.ctx)?;
                let _ = writeln!(out, "{pad}case {pat}:");
            }
            Pattern::Variant { name, bindings } => {
                covered_variants.insert(name.as_str());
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
                if bindings.is_empty() {
                    let _ = writeln!(out, "{pad}case .{name}:");
                } else {
                    if bindings.len() != variant.fields.len() {
                        return Err(unsupported(
                            TARGET,
                            format!("variant `{name}` pattern arity mismatch"),
                        ));
                    }
                    let mut parts = Vec::with_capacity(bindings.len());
                    for (b, f) in bindings.iter().zip(&variant.fields) {
                        if b == "_" {
                            parts.push("_".to_string());
                        } else {
                            fc.locals.insert(b.clone(), f.ty.clone());
                            parts.push(format!("let {b}"));
                        }
                    }
                    let _ = writeln!(out, "{pad}case .{name}({}):", parts.join(", "));
                }
            }
        }
        if arm.body.is_empty() {
            let _ = writeln!(out, "{pad}    break");
        } else {
            for s in &arm.body {
                emit_swift_stmt(out, s, indent + 4, fc)?;
            }
        }
        fc.locals = saved;
    }
    let exhaustive = has_wildcard
        || scr_ty.as_ref().is_some_and(|t| match fc.ctx.resolve_base(t) {
            TypeExpr::Named(n) if n == "Bool" => covered_true && covered_false,
            TypeExpr::Named(n) => fc
                .ctx
                .choices
                .get(n)
                .is_some_and(|c| c.variants.iter().all(|v| covered_variants.contains(v.name.as_str()))),
            _ => false,
        });
    if !exhaustive {
        let _ = writeln!(out, "{pad}default:\n{pad}    break");
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

pub fn emit_swift_stmt(
    out: &mut String,
    stmt: &Stmt,
    indent: usize,
    fc: &mut SwiftFnCtx<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        Stmt::Let { mutable, name, ty, value, .. } => {
            let (var_ty, rhs) = match ty {
                Some(t) => {
                    let _ = swift_type(t, fc.ctx)?;
                    let r = swift_expr::emit_swift_expr(value, Some(t), fc.ctx, &fc.locals)?;
                    (t.clone(), r)
                }
                None => {
                    let r = swift_expr::emit_swift_expr(value, None, fc.ctx, &fc.locals)?;
                    let inferred = swift_expr::infer_swift_type(value, fc.ctx, &fc.locals)
                        .ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?;
                    let _ = swift_type(&inferred, fc.ctx)?;
                    (inferred, r)
                }
            };
            if name == "_" {
                let _ = writeln!(out, "{pad}_ = {rhs}");
            } else {
                let kw = if *mutable { "var" } else { "let" };
                let sw_ty = swift_type(&var_ty, fc.ctx)?;
                let _ = writeln!(out, "{pad}{kw} {name}: {sw_ty} = {rhs}");
                fc.locals.insert(name.clone(), var_ty);
            }
        }
        Stmt::Assign { target, value, .. } => {
            let tgt_ty = swift_expr::infer_swift_type(target, fc.ctx, &fc.locals);
            let lhs = swift_expr::emit_swift_expr(target, None, fc.ctx, &fc.locals)?;
            let rhs = swift_expr::emit_swift_expr(value, tgt_ty.as_ref(), fc.ctx, &fc.locals)?;
            if lhs == rhs {
                let lhs_root = lhs.split(['.', '[']).next().unwrap_or(lhs.as_str());
                let mut tmp = format!("__sal_sa_{}", fc.tmp_seq);
                fc.tmp_seq += 1;
                while fc.locals.contains_key(&tmp) || tmp == lhs || tmp == lhs_root {
                    tmp = format!("__sal_sa_{}", fc.tmp_seq);
                    fc.tmp_seq += 1;
                }
                let _ = writeln!(out, "{pad}do {{ let {tmp} = {lhs}; {lhs} = {tmp} }}");
            } else {
                let _ = writeln!(out, "{pad}{lhs} = {rhs}");
            }
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            emit_swift_if(out, cond, then_body, else_body, indent, false, fc)?;
        }
        Stmt::While { cond, body, .. } => {
            let c = swift_expr::emit_swift_expr(cond, Some(&TypeExpr::named("Bool")), fc.ctx, &fc.locals)?;
            let _ = writeln!(out, "{pad}while {c} {{");
            let saved = fc.locals.clone();
            for s in body {
                emit_swift_stmt(out, s, indent + 4, fc)?;
            }
            fc.locals = saved;
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::Match { scrutinee, arms, .. } => emit_swift_match(out, scrutinee, arms, indent, fc)?,
        Stmt::Return { value, .. } => match value {
            Some(e) => {
                let v = swift_expr::emit_swift_expr(e, Some(fc.fn_ret), fc.ctx, &fc.locals)?;
                if matches!(fc.ctx.resolve_base(fc.fn_ret), TypeExpr::Named(n) if n == "Unit") {
                    if v != "()" {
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
            let v = swift_expr::emit_swift_expr(expr, None, fc.ctx, &fc.locals)?;
            let is_void = swift_expr::infer_swift_type(expr, fc.ctx, &fc.locals)
                .is_some_and(|t| matches!(fc.ctx.resolve_base(&t), TypeExpr::Named(n) if n == "Unit"));
            if is_void {
                let _ = writeln!(out, "{pad}{v}");
            } else {
                let _ = writeln!(out, "{pad}_ = {v}");
            }
        }
    }
    Ok(())
}

pub fn emit_swift_fn(out: &mut String, f: &FnDecl, ctx: &EmitContext) -> Result<(), EmitError> {
    let mut fc = SwiftFnCtx {
        ctx,
        fn_ret: &f.sig.ret,
        locals: BTreeMap::new(),
        tmp_seq: 0,
    };
    let mut params = Vec::with_capacity(f.sig.params.len());
    for p in &f.sig.params {
        let pt = swift_type(&p.ty, ctx)?;
        fc.locals.insert(p.name.clone(), p.ty.clone());
        let item = match p.mode {
            ParamMode::Edit => format!("_ {}: inout {pt}", p.name),
            ParamMode::Read | ParamMode::Take => format!("_ {}: {pt}", p.name),
        };
        params.push(item);
    }
    let ret = swift_type(&f.sig.ret, ctx)?;
    let _ = writeln!(out, "public func {}({}) -> {ret} {{", f.sig.name, params.join(", "));
    for s in &f.body {
        emit_swift_stmt(out, s, 4, &mut fc)?;
    }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit(module: &Module, ctx: &EmitContext) -> Result<String, EmitError> {
    let mut out = String::new();
    out.push_str("// Generated by SAL Stage 0 — Swift 6 checked executable source\n\n");
    let has_fn = module.items.iter().any(|i| matches!(i, Item::Fn(_)));
    let uses_dec = module_uses_decimal(module, ctx)
        || module.items.iter().any(|i| match i {
            Item::Fn(f) => swift_rt::swift_stmts_use_dec(&f.body, ctx),
            _ => false,
        });
    if uses_dec {
        out.push_str("import Foundation\n\n");
    }
    if has_fn {
        swift_rt::emit_swift_int_rt(&mut out);
        if uses_dec {
            swift_rt::emit_swift_decimal_rt(&mut out);
        }
    }
    for item in &module.items {
        match item {
            Item::Unit(u) => {
                let _ = writeln!(out, "public typealias {} = {}\n", u.name, swift_type(&u.base, ctx)?);
            }
            Item::Record(r) => {
                check_not_must(r, TARGET)?;
                let _ = writeln!(out, "public struct {}: Sendable, Equatable {{", r.name);
                let mut init_params = Vec::with_capacity(r.fields.len());
                for f in &r.fields {
                    let ft = swift_type(&f.ty, ctx)?;
                    let _ = writeln!(out, "    public var {}: {ft}", f.name);
                    init_params.push(format!("{}: {ft}", f.name));
                }
                let _ = writeln!(out, "    public init({}) {{", init_params.join(", "));
                for f in &r.fields {
                    let _ = writeln!(out, "        self.{} = {}", f.name, f.name);
                }
                out.push_str("    }\n}\n\n");
            }
            Item::Choice(c) => {
                let _ = writeln!(out, "public enum {}: Sendable, Equatable {{", c.name);
                for v in &c.variants {
                    if v.fields.is_empty() {
                        let _ = writeln!(out, "    case {}", v.name);
                    } else {
                        let mut fs = Vec::with_capacity(v.fields.len());
                        for f in &v.fields {
                            fs.push(format!("{}: {}", f.name, swift_type(&f.ty, ctx)?));
                        }
                        let _ = writeln!(out, "    case {}({})", v.name, fs.join(", "));
                    }
                }
                out.push_str("}\n\n");
            }
            Item::Fn(f) => emit_swift_fn(&mut out, f, ctx)?,
            Item::ExternFn(sig) => {
                let mut params = Vec::with_capacity(sig.params.len());
                for p in &sig.params {
                    let pt = swift_type(&p.ty, ctx)?;
                    let item = match p.mode {
                        ParamMode::Edit => format!("_ {}: inout {pt}", p.name),
                        ParamMode::Read | ParamMode::Take => format!("_ {}: {pt}", p.name),
                    };
                    params.push(item);
                }
                let ret = swift_type(&sig.ret, ctx)?;
                let _ = writeln!(
                    out,
                    "@_silgen_name(\"{}\")\npublic func {}({}) -> {ret}\n",
                    sig.name,
                    sig.name,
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
