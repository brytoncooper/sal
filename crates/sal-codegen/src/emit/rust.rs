#[path = "rust_expr.rs"]
mod rust_expr;

#[path = "rust_ops.rs"]
mod rust_ops;

#[path = "rust_p111.rs"]
mod rust_p111;

#[path = "rust_runtime.rs"]
mod rust_runtime;

use super::contracts::{lower_fn_contracts, stmts_always_returns};
use super::{EmitContext, EmitError, unsupported};
use rust_expr::{
    RsFnState, TARGET, emit_rs_contract_checks, emit_rs_entry_contracts, emit_rs_expr,
    emit_rs_place, emit_rs_return, rs_type,
};
use rust_ops::{rs_ident, rs_int_lit_typed};
use rust_runtime::{RsUses, emit_rs_preamble};
use sal_core::ast::{Expr, FnDecl, Item, MatchArm, ParamMode, Pattern, Stmt, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

fn emit_rs_match_arm(
    out: &mut String,
    arm: &MatchArm,
    scr_ty: &TypeExpr,
    indent: usize,
    ctx: &EmitContext,
    st: &mut RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let saved_l = st.locals.clone();
    let saved_m = st.scalar_muts.clone();
    let saved_r = st.ref_records.clone();
    match &arm.pattern {
        Pattern::Wildcard => {
            let _ = writeln!(out, "{pad}_ => {{");
        }
        Pattern::Bool(b) => {
            let _ = writeln!(out, "{pad}{b} => {{");
        }
        Pattern::Int(n) => {
            let lit = rs_int_lit_typed(*n, ctx.int_width(scr_ty))?;
            let pat = lit.trim_start_matches('(').trim_end_matches(')');
            let _ = writeln!(out, "{pad}{pat} => {{");
        }
        Pattern::Variant { name, bindings } => {
            let (ch, variant) = ctx.resolve_variant_pattern(scr_ty, name, TARGET)?;
            let cname = rs_ident(&ch.name);
            let vname = rs_ident(name);
            if variant.fields.is_empty() {
                let _ = writeln!(out, "{pad}{cname}::{vname} => {{");
            } else {
                let mut pats = Vec::with_capacity(variant.fields.len());
                for (bname, field) in bindings.iter().zip(variant.fields.iter()) {
                    let rf = rs_ident(&field.name);
                    if bname == "_" {
                        pats.push(format!("{rf}: _"));
                    } else {
                        st.scalar_muts.remove(bname.as_str());
                        st.ref_records.remove(bname.as_str());
                        st.locals.insert(bname.clone(), field.ty.clone());
                        let rb = rs_ident(bname);
                        if rb == rf {
                            pats.push(rf);
                        } else {
                            pats.push(format!("{rf}: {rb}"));
                        }
                    }
                }
                let _ = writeln!(out, "{pad}{cname}::{vname} {{ {} }} => {{", pats.join(", "));
            }
        }
    }
    for s in &arm.body {
        emit_rs_stmt(out, s, indent + 4, ctx, st, uses)?;
    }
    st.locals = saved_l;
    st.scalar_muts = saved_m;
    st.ref_records = saved_r;
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

fn emit_rs_match(
    out: &mut String,
    scrutinee: &Expr,
    arms: &[MatchArm],
    indent: usize,
    ctx: &EmitContext,
    st: &mut RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let scr_ty = ctx
        .infer_expr_type(scrutinee, &st.locals)
        .ok_or_else(|| unsupported(TARGET, "match on unknown scrutinee type"))?;
    let scr_expr = emit_rs_expr(scrutinee, Some(&scr_ty), ctx, st, uses)?;
    if scr_expr.contains('{') {
        let _ = writeln!(out, "{pad}match ({scr_expr}) {{");
    } else {
        let _ = writeln!(out, "{pad}match {scr_expr} {{");
    }
    for arm in arms {
        emit_rs_match_arm(out, arm, &scr_ty, indent + 4, ctx, st, uses)?;
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

// @sace-calls emit_rs_return
fn emit_rs_stmt(
    out: &mut String,
    stmt: &Stmt,
    indent: usize,
    ctx: &EmitContext,
    st: &mut RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        Stmt::Let { mutable, name, ty, value, .. } => {
            let m = if *mutable { "mut " } else { "" };
            let rname = rs_ident(name);
            let rhs = emit_rs_expr(value, ty.as_ref(), ctx, st, uses)?;
            if let Some(t) = ty {
                let t_rs = rs_type(t, ctx, uses)?;
                let _ = writeln!(out, "{pad}let {m}{rname}: {t_rs} = {rhs};");
                st.scalar_muts.remove(name.as_str());
                st.ref_records.remove(name.as_str());
                st.locals.insert(name.clone(), t.clone());
            } else {
                let inferred = ctx
                    .infer_expr_type(value, &st.locals)
                    .ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?;
                let _ = rs_type(&inferred, ctx, uses)?;
                let _ = writeln!(out, "{pad}let {m}{rname} = {rhs};");
                st.scalar_muts.remove(name.as_str());
                st.ref_records.remove(name.as_str());
                st.locals.insert(name.clone(), inferred);
            }
        }
        Stmt::Assign { target, value, .. } => {
            let target_ty = ctx.infer_expr_type(target, &st.locals);
            let lhs = match target {
                Expr::Var(v, _) if st.ref_records.contains(v.as_str()) => {
                    format!("*{}", rs_ident(v))
                }
                _ => emit_rs_place(target, ctx, st, uses)?,
            };
            let rhs = emit_rs_expr(value, target_ty.as_ref(), ctx, st, uses)?;
            let _ = writeln!(out, "{pad}{lhs} = {rhs};");
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let bt = TypeExpr::named("Bool");
            let _ = writeln!(out, "{pad}if ({}) {{", emit_rs_expr(cond, Some(&bt), ctx, st, uses)?);
            let saved_l = st.locals.clone();
            let saved_m = st.scalar_muts.clone();
            let saved_r = st.ref_records.clone();
            for s in then_body {
                emit_rs_stmt(out, s, indent + 4, ctx, st, uses)?;
            }
            st.locals = saved_l.clone();
            st.scalar_muts = saved_m.clone();
            st.ref_records = saved_r.clone();
            if !else_body.is_empty() {
                let _ = writeln!(out, "{pad}}} else {{");
                for s in else_body {
                    emit_rs_stmt(out, s, indent + 4, ctx, st, uses)?;
                }
                st.locals = saved_l;
                st.scalar_muts = saved_m;
                st.ref_records = saved_r;
            }
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::ForRange { .. } => return Err(unsupported(TARGET, "`for` range without an integer type")),
        Stmt::Break(_) => out.push_str(&format!("{pad}break;\n")),
        Stmt::Continue(_) => out.push_str(&format!("{pad}continue;\n")),
        Stmt::While { cond, body, .. } => {
            let bt = TypeExpr::named("Bool");
            let _ = writeln!(out, "{pad}while ({}) {{", emit_rs_expr(cond, Some(&bt), ctx, st, uses)?);
            let saved_l = st.locals.clone();
            let saved_m = st.scalar_muts.clone();
            let saved_r = st.ref_records.clone();
            for s in body {
                emit_rs_stmt(out, s, indent + 4, ctx, st, uses)?;
            }
            st.locals = saved_l;
            st.scalar_muts = saved_m;
            st.ref_records = saved_r;
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::Return { value, .. } => {
            emit_rs_return(out, value.as_ref(), indent, ctx, st, uses)?;
        }
        Stmt::Expr { expr, .. } => {
            let _ = writeln!(out, "{pad}{};", emit_rs_expr(expr, None, ctx, st, uses)?);
        }
        Stmt::Match { scrutinee, arms, .. } => {
            emit_rs_match(out, scrutinee, arms, indent, ctx, st, uses)?;
        }
    }
    Ok(())
}

fn emit_rs_fn(
    out: &mut String,
    f: &FnDecl,
    ctx: &EmitContext,
    uses: &mut RsUses,
) -> Result<(), EmitError> {
    // @sace-calls lower_fn_contracts
    // @sace-calls stmts_always_returns
    let lc = lower_fn_contracts(f, "sal_old_", "sal_res");
    let mut params = Vec::with_capacity(f.sig.params.len());
    let mut state = RsFnState {
        scalar_muts: BTreeSet::new(),
        ref_records: BTreeSet::new(),
        locals: BTreeMap::new(),
        ret_ty: &f.sig.ret,
        ensures: &lc.ensures,
        result_name: &lc.result_name,
    };
    for p in &f.sig.params {
        let t = rs_type(&p.ty, ctx, uses)?;
        let is_rec = ctx.is_record_type(&p.ty);
        let pname = rs_ident(&p.name);
        state.locals.insert(p.name.clone(), p.ty.clone());
        match (p.mode, is_rec) {
            (ParamMode::Edit, true) => {
                state.ref_records.insert(p.name.as_str());
                params.push(format!("{pname}: &mut {t}"));
            }
            (ParamMode::Edit, false) => {
                state.scalar_muts.insert(p.name.as_str());
                params.push(format!("{pname}: &mut {t}"));
            }
            (ParamMode::Read, true) => {
                state.ref_records.insert(p.name.as_str());
                params.push(format!("{pname}: &{t}"));
            }
            _ => params.push(format!("{pname}: {t}")),
        }
    }
    let ret = rs_type(&f.sig.ret, ctx, uses)?;
    let _ = writeln!(out, "pub fn {}({}) -> {ret} {{", rs_ident(&f.sig.name), params.join(", "));
    if !lc.requires.is_empty() || !lc.old_bindings.is_empty() {
        emit_rs_entry_contracts(out, &lc, ctx, &mut state, uses)?;
    }
    for s in &f.body {
        emit_rs_stmt(out, s, 4, ctx, &mut state, uses)?;
    }
    if ctx.resolve_base(&f.sig.ret) == &TypeExpr::named("Unit")
        && !lc.ensures.is_empty()
        && !stmts_always_returns(&f.body)
    {
        emit_rs_contract_checks(out, &lc.ensures, 4, ctx, &state, uses)?;
    }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit(items: &[&Item], ctx: &EmitContext) -> Result<String, EmitError> {
    let mut uses = RsUses::default();
    let mut body = String::new();
    for &item in items {
        match item {
            Item::Unit(u) => {
                let _ = writeln!(
                    body,
                    "pub type {} = {};",
                    rs_ident(&u.name),
                    rs_type(&u.base, ctx, &mut uses)?
                );
            }
            Item::Record(r) => {
                let _ = writeln!(
                    body,
                    "#[derive(Debug, Clone, PartialEq)]\npub struct {} {{",
                    rs_ident(&r.name)
                );
                for f in &r.fields {
                    let _ = writeln!(
                        body,
                        "    pub {}: {},",
                        rs_ident(&f.name),
                        rs_type(&f.ty, ctx, &mut uses)?
                    );
                }
                body.push_str("}\n\n");
            }
            Item::Choice(c) => {
                let _ = writeln!(
                    body,
                    "#[derive(Debug, Clone, PartialEq)]\npub enum {} {{",
                    rs_ident(&c.name)
                );
                for v in &c.variants {
                    let vname = rs_ident(&v.name);
                    if v.fields.is_empty() {
                        let _ = writeln!(body, "    {vname},");
                    } else {
                        let mut fs = Vec::with_capacity(v.fields.len());
                        for f in &v.fields {
                            fs.push(format!(
                                "{}: {}",
                                rs_ident(&f.name),
                                rs_type(&f.ty, ctx, &mut uses)?
                            ));
                        }
                        let _ = writeln!(body, "    {vname} {{ {} }},", fs.join(", "));
                    }
                }
                body.push_str("}\n\n");
            }
            Item::Fn(f) => emit_rs_fn(&mut body, f, ctx, &mut uses)?,
            Item::ExternFn(sig) => {
                return Err(unsupported(TARGET, format!("extern function `{}`", sig.name)));
            }
            // Tests run only in the interpreter; targets never emit them.
            Item::Test(_) => {}
            Item::Interface(i) => return Err(unsupported(TARGET, format!("interface `{}`", i.name))),
        }
    }
    let mut out = String::with_capacity(body.len() + 512);
    emit_rs_preamble(&mut out, &uses);
    out.push_str(&body);
    Ok(out)
}
