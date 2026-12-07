#[path = "st_checked.rs"]
mod st_checked;

#[path = "st_expr.rs"]
mod st_expr;

use super::{
    EmitContext, EmitError, check_call_aliasing, check_choice_no_payload, check_not_must,
    unsupported,
};
use sal_core::ast::{
    CallArg, Expr, FnDecl, Item, MatchArm, Module, ParamMode, Pattern, RecordDecl, Stmt, TypeExpr,
};
use st_checked::{
    StModuleTracker, TARGET, emit_record_topo, emit_st_checked_helpers, emit_st_record_ctors,
};
use st_expr::{emit_st_expr, st_infer_ty, st_int_of, st_resolve_ctor_field, st_type};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub struct StFnCtx<'a> {
    fn_name: &'a str,
    ctx: &'a EmitContext,
    locals: &'a BTreeMap<String, TypeExpr>,
    trk: &'a mut StModuleTracker,
}

pub fn collect_st_locals(
    stmts: &[Stmt],
    ctx: &EmitContext,
    locals: &mut BTreeMap<String, TypeExpr>,
    seen: &mut BTreeSet<String>,
    decls: &mut Vec<(String, String)>,
) -> Result<(), EmitError> {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                if !seen.insert(name.clone()) {
                    return Err(unsupported(TARGET, format!("shadowed local `{name}` in PLC VAR block")));
                }
                if let Some(t) = ty {
                    let _ = st_type(t, ctx)?;
                }
                let var_ty = match ty {
                    Some(t) => t.clone(),
                    None => st_infer_ty(value, None, ctx, locals)
                        .ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?,
                };
                let st_ty = st_type(&var_ty, ctx)?;
                decls.push((name.clone(), st_ty));
                locals.insert(name.clone(), var_ty);
            }
            Stmt::If { then_body, else_body, .. } => {
                collect_st_locals(then_body, ctx, locals, seen, decls)?;
                collect_st_locals(else_body, ctx, locals, seen, decls)?;
            }
            Stmt::While { body, .. } => collect_st_locals(body, ctx, locals, seen, decls)?,
            Stmt::Match { arms, .. } => {
                for arm in arms {
                    if let Pattern::Variant { name, bindings } = &arm.pattern
                        && !bindings.is_empty()
                    {
                        return Err(unsupported(TARGET, format!("choice variant `{name}` with payload bindings")));
                    }
                    collect_st_locals(&arm.body, ctx, locals, seen, decls)?;
                }
            }
            Stmt::Assign { .. } | Stmt::Return { .. } | Stmt::Expr { .. } => {}
        }
    }
    Ok(())
}

pub fn emit_st_record_assign(
    out: &mut String,
    lhs_path: &str,
    callee: &str,
    args: &[CallArg],
    indent: usize,
    st: &mut StFnCtx<'_>,
) -> Result<(), EmitError> {
    check_call_aliasing(args, TARGET)?;
    let rec = st
        .ctx
        .records
        .get(callee)
        .ok_or_else(|| unsupported(TARGET, format!("unknown record `{callee}`")))?;
    let pad = " ".repeat(indent);
    for (idx, a) in args.iter().enumerate() {
        let field = st_resolve_ctor_field(&rec.fields, a, idx)?;
        let field_lhs = format!("{lhs_path}.{}", field.name);
        if let Expr::Call { callee: inner_callee, args: inner_args, .. } = &a.expr
            && st.ctx.records.contains_key(inner_callee)
        {
            emit_st_record_assign(out, &field_lhs, inner_callee, inner_args, indent, st)?;
        } else {
            let v = emit_st_expr(&a.expr, Some(&field.ty), st.ctx, st.locals, st.trk)?;
            let _ = writeln!(out, "{pad}{field_lhs} := {v};");
        }
    }
    Ok(())
}

pub fn emit_st_match(
    out: &mut String,
    scrutinee: &Expr,
    arms: &[MatchArm],
    indent: usize,
    st: &mut StFnCtx<'_>,
) -> Result<(), EmitError> {
    let scr_ty = st_infer_ty(scrutinee, None, st.ctx, st.locals)
        .ok_or_else(|| unsupported(TARGET, "match on untyped scrutinee"))?;
    let valid_scr = st_int_of(&scr_ty, st.ctx).is_some()
        || matches!(
            st.ctx.resolve_base(&scr_ty),
            TypeExpr::Named(n) if n == "Bool" || st.ctx.choices.contains_key(n)
        );
    if !valid_scr {
        return Err(unsupported(TARGET, format!("match on `{scr_ty}`")));
    }
    let scr_st = emit_st_expr(scrutinee, Some(&scr_ty), st.ctx, st.locals, st.trk)?;
    let pad = " ".repeat(indent);
    let arm_pad = " ".repeat(indent + 4);
    let _ = writeln!(out, "{pad}CASE {scr_st} OF");
    let mut wildcard_arm: Option<&MatchArm> = None;
    for arm in arms {
        match &arm.pattern {
            Pattern::Wildcard => wildcard_arm = Some(arm),
            Pattern::Int(n) => {
                let _ = writeln!(out, "{arm_pad}{n}:");
                for s in &arm.body {
                    emit_st_stmt(out, s, indent + 8, st)?;
                }
            }
            Pattern::Bool(b) => {
                let _ = writeln!(out, "{arm_pad}{}:", if *b { "TRUE" } else { "FALSE" });
                for s in &arm.body {
                    emit_st_stmt(out, s, indent + 8, st)?;
                }
            }
            Pattern::Variant { name, bindings } => {
                if !bindings.is_empty() {
                    return Err(unsupported(TARGET, format!("choice variant `{name}` with payload bindings")));
                }
                let _ = writeln!(out, "{arm_pad}{name}:");
                for s in &arm.body {
                    emit_st_stmt(out, s, indent + 8, st)?;
                }
            }
        }
    }
    if let Some(w_arm) = wildcard_arm {
        let _ = writeln!(out, "{pad}ELSE");
        for s in &w_arm.body {
            emit_st_stmt(out, s, indent + 4, st)?;
        }
    }
    let _ = writeln!(out, "{pad}END_CASE;");
    Ok(())
}

fn emit_st_stmt(
    out: &mut String,
    stmt: &Stmt,
    indent: usize,
    st: &mut StFnCtx<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        Stmt::Let { name, value, .. } => {
            if let Expr::Call { callee, args, .. } = value
                && st.ctx.records.contains_key(callee)
            {
                emit_st_record_assign(out, name, callee, args, indent, st)?;
            } else {
                let rhs = emit_st_expr(value, st.locals.get(name), st.ctx, st.locals, st.trk)?;
                let _ = writeln!(out, "{pad}{name} := {rhs};");
            }
        }
        Stmt::Assign { target, value, .. } => {
            let lhs = emit_st_expr(target, None, st.ctx, st.locals, st.trk)?;
            if let Expr::Call { callee, args, .. } = value
                && st.ctx.records.contains_key(callee)
            {
                emit_st_record_assign(out, &lhs, callee, args, indent, st)?;
            } else {
                let exp = st_infer_ty(target, None, st.ctx, st.locals);
                let rhs = emit_st_expr(value, exp.as_ref(), st.ctx, st.locals, st.trk)?;
                let _ = writeln!(out, "{pad}{lhs} := {rhs};");
            }
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let b = TypeExpr::named("Bool");
            let c = emit_st_expr(cond, Some(&b), st.ctx, st.locals, st.trk)?;
            let _ = writeln!(out, "{pad}IF {c} THEN");
            for s in then_body {
                emit_st_stmt(out, s, indent + 4, st)?;
            }
            if !else_body.is_empty() {
                let _ = writeln!(out, "{pad}ELSE");
                for s in else_body {
                    emit_st_stmt(out, s, indent + 4, st)?;
                }
            }
            let _ = writeln!(out, "{pad}END_IF;");
        }
        Stmt::While { cond, body, .. } => {
            let b = TypeExpr::named("Bool");
            let c = emit_st_expr(cond, Some(&b), st.ctx, st.locals, st.trk)?;
            let _ = writeln!(out, "{pad}WHILE {c} DO");
            for s in body {
                emit_st_stmt(out, s, indent + 4, st)?;
            }
            let _ = writeln!(out, "{pad}END_WHILE;");
        }
        Stmt::Match { scrutinee, arms, .. } => emit_st_match(out, scrutinee, arms, indent, st)?,
        Stmt::Return { value, .. } => {
            let fn_name = st.fn_name;
            if let Some(Expr::Call { callee, args, .. }) = value
                && st.ctx.records.contains_key(callee)
            {
                emit_st_record_assign(out, fn_name, callee, args, indent, st)?;
                let _ = writeln!(out, "{pad}RETURN;");
            } else if let Some(e) = value {
                let exp = st.ctx.functions.get(fn_name).map(|s| &s.ret);
                let v = emit_st_expr(e, exp, st.ctx, st.locals, st.trk)?;
                let _ = writeln!(out, "{pad}{fn_name} := {v};\n{pad}RETURN;");
            } else {
                let _ = writeln!(out, "{pad}RETURN;");
            }
        }
        Stmt::Expr { expr, .. } => {
            let v = emit_st_expr(expr, None, st.ctx, st.locals, st.trk)?;
            let _ = writeln!(out, "{pad}{v};");
        }
    }
    Ok(())
}

pub fn emit_st_fn(
    out: &mut String,
    f: &FnDecl,
    ctx: &EmitContext,
    trk: &mut StModuleTracker,
) -> Result<(), EmitError> {
    let ret = if ctx.resolve_base(&f.sig.ret) == &TypeExpr::named("Unit") {
        "BOOL".to_string()
    } else {
        st_type(&f.sig.ret, ctx)?
    };
    let mut locals = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut input_decls = Vec::new();
    let mut inout_decls = Vec::new();
    for p in &f.sig.params {
        let pt = st_type(&p.ty, ctx)?;
        locals.insert(p.name.clone(), p.ty.clone());
        seen.insert(p.name.clone());
        if p.mode == ParamMode::Edit {
            inout_decls.push((p.name.as_str(), pt));
        } else {
            input_decls.push((p.name.as_str(), pt));
        }
    }
    let mut local_decls = Vec::new();
    collect_st_locals(&f.body, ctx, &mut locals, &mut seen, &mut local_decls)?;

    let _ = writeln!(out, "FUNCTION {} : {ret}", f.sig.name);
    for (kw, decls) in [
        ("VAR_INPUT", &input_decls[..]),
        ("VAR_IN_OUT", &inout_decls[..]),
    ] {
        if !decls.is_empty() {
            let _ = writeln!(out, "{kw}");
            for (name, ty) in decls {
                let _ = writeln!(out, "    {name} : {ty};");
            }
            out.push_str("END_VAR\n");
        }
    }
    if !local_decls.is_empty() {
        out.push_str("VAR\n");
        for (name, ty) in &local_decls {
            let _ = writeln!(out, "    {name} : {ty};");
        }
        out.push_str("END_VAR\n");
    }
    let mut fn_ctx = StFnCtx { fn_name: &f.sig.name, ctx, locals: &locals, trk };
    for s in &f.body {
        emit_st_stmt(out, s, 4, &mut fn_ctx)?;
    }
    out.push_str("END_FUNCTION\n\n");
    Ok(())
}

pub fn emit(module: &Module, ctx: &EmitContext) -> Result<String, EmitError> {
    let mut out = String::new();
    out.push_str("(* Generated by SAL Stage 0 — IEC 61131-3 Structured Text for PLCs *)\n\n");

    let mut rec_map: BTreeMap<&str, &RecordDecl> = BTreeMap::new();
    let mut rec_names: Vec<&str> = Vec::new();
    for item in &module.items {
        match item {
            Item::Unit(u) => {
                let _ = st_type(&u.base, ctx)?;
            }
            Item::Record(r) => {
                check_not_must(r, TARGET)?;
                for f in &r.fields {
                    let _ = st_type(&f.ty, ctx)?;
                }
                rec_map.insert(r.name.as_str(), r);
                rec_names.push(r.name.as_str());
            }
            Item::Choice(c) => {
                check_choice_no_payload(c, TARGET)?;
                let names: Vec<&str> = c.variants.iter().map(|v| v.name.as_str()).collect();
                let _ = writeln!(out, "TYPE {} : ({});\nEND_TYPE\n", c.name, names.join(", "));
            }
            Item::Fn(_) => {}
            Item::ExternFn(sig) => return Err(unsupported(TARGET, format!("extern function `{}`", sig.name))),
            Item::Interface(i) => return Err(unsupported(TARGET, format!("interface `{}`", i.name))),
        }
    }

    let mut visited = BTreeSet::new();
    let mut ordered_recs = Vec::new();
    for name in rec_names {
        emit_record_topo(name, &rec_map, &mut visited, &mut ordered_recs, ctx);
    }
    for r in ordered_recs {
        let _ = writeln!(out, "TYPE {} :\nSTRUCT", r.name);
        for f in &r.fields {
            let ft = st_type(&f.ty, ctx)?;
            let _ = writeln!(out, "    {} : {ft};", f.name);
        }
        out.push_str("END_STRUCT;\nEND_TYPE\n\n");
    }

    let mut trk = StModuleTracker { helpers: BTreeSet::new(), ctors: BTreeSet::new() };
    let mut fn_buf = String::new();
    for item in &module.items {
        if let Item::Fn(f) = item {
            emit_st_fn(&mut fn_buf, f, ctx, &mut trk)?;
        }
    }

    emit_st_checked_helpers(&mut out, &trk.helpers);
    emit_st_record_ctors(&mut out, &trk.ctors, ctx)?;
    out.push_str(&fn_buf);
    Ok(out)
}
