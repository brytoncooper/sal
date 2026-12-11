#[path = "st_checked.rs"]
mod st_checked;

#[path = "st_expr.rs"]
mod st_expr;

use super::contracts::{lower_fn_contracts, stmts_always_returns};
use super::order::{functions_in_dependency_order, types_in_dependency_order};
use super::{
    EmitContext, EmitError, check_call_aliasing, check_choice_no_payload,
    unsupported,
};
use sal_core::ast::{CallArg, Expr, FnDecl, Item, MatchArm, ParamMode, Pattern, Stmt, TypeExpr};
use st_checked::{
    ST_FAULT_GUARD, StModuleTracker, TARGET, collect_st_locals, emit_st_checked_helpers,
    emit_st_record_ctors, prepare_st_contract_locals, st_ident, st_register_unique,
};
use st_expr::{StExprCtx, st_infer_ty, st_int_of, st_resolve_ctor_field, st_return_type, st_type};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub struct StFnCtx<'a> {
    fn_name: &'a str,
    ctx: &'a EmitContext,
    locals: &'a BTreeMap<String, TypeExpr>,
    trk: &'a mut StModuleTracker,
    temps: Vec<String>,
    ensures: &'a [Expr],
    result_name: &'a str,
}

impl StFnCtx<'_> {
    // @sace-calls emit_st_expr
    fn expr(
        &mut self,
        out: &mut String,
        indent: usize,
        expr: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Result<String, EmitError> {
        StExprCtx {
            out,
            pad: &" ".repeat(indent),
            ctx: self.ctx,
            locals: self.locals,
            trk: self.trk,
            temps: &mut self.temps,
        }
        .emit_st_expr(expr, expected)
    }
}

fn emit_st_contract_checks(
    out: &mut String,
    clauses: &[Expr],
    indent: usize,
    st: &mut StFnCtx<'_>,
) -> Result<(), EmitError> {
    let bool_ty = TypeExpr::named("Bool");
    let pad = " ".repeat(indent);
    for clause in clauses {
        let cond = st.expr(out, indent, clause, Some(&bool_ty))?;
        let _ = writeln!(
            out,
            "{pad}IF NOT ({cond}) THEN\n{pad}    SAL_FAULT := TRUE;\n{pad}    SAL_FAULT_CODE := 4;\n{pad}    RETURN;\n{pad}END_IF;"
        );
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
        let field_lhs = format!("{lhs_path}.{}", st_ident(&field.name));
        if let Expr::Call {
            callee: inner_callee,
            args: inner_args,
            ..
        } = &a.expr
            && st.ctx.records.contains_key(inner_callee)
        {
            emit_st_record_assign(out, &field_lhs, inner_callee, inner_args, indent, st)?;
        } else {
            let v = st.expr(out, indent, &a.expr, Some(&field.ty))?;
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
    let scr_st = st.expr(out, indent, scrutinee, Some(&scr_ty))?;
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
                    return Err(unsupported(
                        TARGET,
                        format!("choice variant `{name}` with payload bindings"),
                    ));
                }
                let _ = writeln!(out, "{arm_pad}{}:", st_ident(name));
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

// @sace-calls emit_st_contract_checks
fn emit_st_stmt(
    out: &mut String,
    stmt: &Stmt,
    indent: usize,
    st: &mut StFnCtx<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        Stmt::Let { name, value, .. } => {
            let lhs = st_ident(name);
            if let Expr::Call { callee, args, .. } = value
                && st.ctx.records.contains_key(callee)
            {
                emit_st_record_assign(out, &lhs, callee, args, indent, st)?;
            } else {
                let rhs = st.expr(out, indent, value, st.locals.get(name))?;
                let _ = writeln!(out, "{pad}{lhs} := {rhs};");
            }
        }
        Stmt::Assign { target, value, .. } => {
            let lhs = st.expr(out, indent, target, None)?;
            if let Expr::Call { callee, args, .. } = value
                && st.ctx.records.contains_key(callee)
            {
                emit_st_record_assign(out, &lhs, callee, args, indent, st)?;
            } else {
                let exp = st_infer_ty(target, None, st.ctx, st.locals);
                let rhs = st.expr(out, indent, value, exp.as_ref())?;
                let _ = writeln!(out, "{pad}{lhs} := {rhs};");
            }
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let b = TypeExpr::named("Bool");
            let c = st.expr(out, indent, cond, Some(&b))?;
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
        Stmt::ForRange { .. } => return Err(unsupported(TARGET, "`for` loop not lowered to `while`")),
        Stmt::Break(_) => { let _ = writeln!(out, "{pad}EXIT;"); }
        Stmt::Continue(_) => { let _ = writeln!(out, "{pad}CONTINUE;"); }
        Stmt::While { cond, body, .. } => {
            let b = TypeExpr::named("Bool");
            let mut setup = String::new();
            let c = st.expr(&mut setup, indent + 4, cond, Some(&b))?;
            if setup.is_empty() {
                let _ = writeln!(out, "{pad}WHILE {c} DO");
            } else {
                let _ = writeln!(out, "{pad}WHILE TRUE DO");
                out.push_str(&setup);
                let _ = writeln!(out, "{pad}    IF NOT ({c}) THEN EXIT; END_IF;");
            }
            for s in body {
                emit_st_stmt(out, s, indent + 4, st)?;
            }
            let _ = writeln!(out, "{pad}END_WHILE;");
        }
        Stmt::Match {
            scrutinee, arms, ..
        } => emit_st_match(out, scrutinee, arms, indent, st)?,
        Stmt::Return { value, .. } => {
            let fn_name = st.fn_name;
            let ret_var = st_ident(fn_name);
            let ensures = st.ensures;
            let res_name = st.result_name;
            let is_unit = st.ctx.functions.get(fn_name).is_some_and(|s| {
                matches!(st.ctx.resolve_base(&s.ret), TypeExpr::Named(n) if n == "Unit")
            });
            if is_unit {
                if let Some(e) = value && !matches!(e, Expr::Var(n, _) if n == "Unit") {
                    let _ = st.expr(out, indent, e, None)?;
                }
                if !ensures.is_empty() {
                    emit_st_contract_checks(out, ensures, indent, st)?;
                }
                let _ = writeln!(out, "{pad}RETURN;");
            } else if let Some(Expr::Call { callee, args, .. }) = value
                && st.ctx.records.contains_key(callee)
            {
                let dst = if ensures.is_empty() { ret_var.as_str() } else { res_name };
                emit_st_record_assign(out, dst, callee, args, indent, st)?;
                if !ensures.is_empty() {
                    emit_st_contract_checks(out, ensures, indent, st)?;
                    let _ = writeln!(out, "{pad}{ret_var} := {res_name};");
                }
                let _ = writeln!(out, "{pad}RETURN;");
            } else if let Some(e) = value {
                let exp = st.ctx.functions.get(fn_name).map(|s| &s.ret);
                let v = st.expr(out, indent, e, exp)?;
                if ensures.is_empty() {
                    let _ = writeln!(out, "{pad}{ret_var} := {v};\n{pad}RETURN;");
                } else {
                    let _ = writeln!(out, "{pad}{res_name} := {v};");
                    emit_st_contract_checks(out, ensures, indent, st)?;
                    let _ = writeln!(out, "{pad}{ret_var} := {res_name};\n{pad}RETURN;");
                }
            } else {
                if !ensures.is_empty() {
                    emit_st_contract_checks(out, ensures, indent, st)?;
                }
                let _ = writeln!(out, "{pad}RETURN;");
            }
        }
        Stmt::Expr { expr, .. } => {
            let _ = st.expr(out, indent, expr, None)?;
        }
    }
    Ok(())
}

// @sace-calls collect_st_locals prepare_st_contract_locals emit_st_contract_checks lower_fn_contracts stmts_always_returns
pub fn emit_st_fn(
    out: &mut String,
    f: &FnDecl,
    ctx: &EmitContext,
    trk: &mut StModuleTracker,
) -> Result<(), EmitError> {
    let ret = st_return_type(&f.sig.ret, ctx)?;
    let emitted_fn = st_ident(&f.sig.name);
    let mut locals = BTreeMap::new();
    let mut seen = BTreeSet::from([emitted_fn.to_ascii_uppercase()]);
    let mut input_decls = Vec::new();
    let mut inout_decls = Vec::new();
    for p in &f.sig.params {
        let pt = st_type(&p.ty, ctx)?;
        let pname = st_register_unique(&mut seen, &p.name, "parameter")?;
        locals.insert(p.name.clone(), p.ty.clone());
        if p.mode == ParamMode::Edit {
            inout_decls.push((pname, pt));
        } else {
            input_decls.push((pname, pt));
        }
    }
    let mut local_decls = Vec::new();
    collect_st_locals(&f.body, ctx, &mut locals, &mut seen, &mut local_decls)?;
    let lc = lower_fn_contracts(f, "SAL_OLD_", "SAL_RES");
    prepare_st_contract_locals(f, &ret, &lc, ctx, &mut locals, &mut local_decls)?;

    inout_decls.extend([
        ("SAL_FAULT".to_string(), "BOOL".to_string()),
        ("SAL_FAULT_CODE".to_string(), "DINT".to_string()),
    ]);
    let mut fn_ctx = StFnCtx {
        fn_name: &f.sig.name,
        ctx,
        locals: &locals,
        trk,
        temps: Vec::new(),
        ensures: &lc.ensures,
        result_name: &lc.result_name,
    };
    let mut body = format!("    {ST_FAULT_GUARD}\n");
    emit_st_contract_checks(&mut body, &lc.requires, 4, &mut fn_ctx)?;
    for (old_name, old_expr) in &lc.old_bindings {
        let val = fn_ctx.expr(&mut body, 4, old_expr, locals.get(old_name))?;
        let _ = writeln!(body, "    {old_name} := {val};");
    }
    for stmt in &f.body {
        emit_st_stmt(&mut body, stmt, 4, &mut fn_ctx)?;
    }
    if ctx.resolve_base(&f.sig.ret) == &TypeExpr::named("Unit")
        && !lc.ensures.is_empty()
        && !stmts_always_returns(&f.body)
    {
        emit_st_contract_checks(&mut body, &lc.ensures, 4, &mut fn_ctx)?;
    }

    let _ = writeln!(out, "FUNCTION {emitted_fn} : {ret}");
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
    if !local_decls.is_empty() || !fn_ctx.temps.is_empty() {
        out.push_str("VAR\n");
        for (name, ty) in &local_decls {
            let _ = writeln!(out, "    {name} : {ty};");
        }
        for (index, ty) in fn_ctx.temps.iter().enumerate() {
            let _ = writeln!(out, "    SAL_TEMP_{index} : {ty};");
        }
        out.push_str("END_VAR\n");
    }
    out.push_str(&body);
    out.push_str("END_FUNCTION\n\n");
    Ok(())
}

pub fn emit(items: &[&Item], ctx: &EmitContext) -> Result<String, EmitError> {
    let mut out = String::new();
    out.push_str("(* Generated by SAL Stage 0 — IEC 61131-3 Structured Text for PLCs *)\n\n");

    for &item in items {
        match item {
            Item::ExternFn(sig) => {
                return Err(unsupported(
                    TARGET,
                    format!("extern function `{}`", sig.name),
                ));
            }
            Item::Interface(i) => {
                return Err(unsupported(TARGET, format!("interface `{}`", i.name)));
            }
            _ => {}
        }
    }

    let mut seen_types = BTreeSet::new();
    // @sace-calls types_in_dependency_order
    for item in types_in_dependency_order(items, TARGET)? {
        match item {
            Item::Unit(u) => {
                let _ = st_type(&u.base, ctx)?;
            }
            Item::Choice(c) => {
                check_choice_no_payload(c, TARGET)?;
                let cname = st_register_unique(&mut seen_types, &c.name, "choice")?;
                let mut seen_variants = BTreeSet::new();
                let mut names = Vec::with_capacity(c.variants.len());
                for v in &c.variants {
                    names.push(st_register_unique(&mut seen_variants, &v.name, "variant")?);
                }
                let _ = writeln!(out, "TYPE {cname} : ({});\nEND_TYPE\n", names.join(", "));
            }
            Item::Record(r) => {
                let rname = st_register_unique(&mut seen_types, &r.name, "record")?;
                let mut seen_fields = BTreeSet::new();
                let _ = writeln!(out, "TYPE {rname} :\nSTRUCT");
                for f in &r.fields {
                    let ft = st_type(&f.ty, ctx)?;
                    let fname = st_register_unique(&mut seen_fields, &f.name, "field")?;
                    let _ = writeln!(out, "    {fname} : {ft};");
                }
                out.push_str("END_STRUCT;\nEND_TYPE\n\n");
            }
            _ => {}
        }
    }

    let mut trk = StModuleTracker {
        helpers: BTreeSet::new(),
        ctors: BTreeSet::new(),
        p111: BTreeSet::new(),
    };
    let mut fn_buf = String::new();
    let mut seen_fns = BTreeSet::new();
    // @sace-calls functions_in_dependency_order
    for item in functions_in_dependency_order(items, TARGET)? {
        if let Item::Fn(f) = item {
            let _ = st_register_unique(&mut seen_fns, &f.sig.name, "function")?;
            emit_st_fn(&mut fn_buf, f, ctx, &mut trk)?;
        }
    }

    emit_st_checked_helpers(&mut out, &trk.helpers);
    emit_st_record_ctors(&mut out, &trk.ctors, ctx)?;
    trk.p111.iter().for_each(|helper| out.push_str(helper));
    out.push_str(&fn_buf);
    Ok(out)
}
