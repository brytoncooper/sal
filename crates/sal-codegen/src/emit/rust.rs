#[path = "rust_expr.rs"]
mod rust_expr;

#[path = "rust_ops.rs"]
mod rust_ops;

#[path = "rust_runtime.rs"]
mod rust_runtime;

use super::{EmitContext, EmitError, check_not_must, unsupported};
use rust_expr::{
    RsFnState, TARGET, emit_rs_expr, emit_rs_place, rs_resolve_expr_ty, rs_type,
};
use rust_ops::rs_int_lit_typed;
use rust_runtime::{RsUses, emit_rs_preamble};
use sal_core::ast::{Expr, FnDecl, Item, MatchArm, Module, ParamMode, Pattern, Stmt, TypeExpr};
use sal_core::numeric::IntWidth;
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
    let scr_base = ctx.resolve_base(scr_ty);
    match &arm.pattern {
        Pattern::Wildcard => {
            let _ = writeln!(out, "{pad}_ => {{");
        }
        Pattern::Bool(b) => {
            let _ = writeln!(out, "{pad}{b} => {{");
        }
        Pattern::Int(n) => {
            let w = match scr_base {
                TypeExpr::Named(name) => IntWidth::from_type_name(name),
                _ => None,
            };
            let lit = rs_int_lit_typed(*n, w)?;
            let pat = lit.trim_start_matches('(').trim_end_matches(')');
            let _ = writeln!(out, "{pad}{pat} => {{");
        }
        Pattern::Variant { name, bindings } => {
            let TypeExpr::Named(cname) = scr_base else {
                return Err(unsupported(TARGET, format!("variant pattern `{name}` on non-choice")));
            };
            let ch = ctx
                .choices
                .get(cname)
                .ok_or_else(|| unsupported(TARGET, format!("unknown choice `{cname}`")))?;
            let variant = ch
                .variants
                .iter()
                .find(|v| v.name == *name)
                .ok_or_else(|| unsupported(TARGET, format!("unknown variant `{name}`")))?;
            if variant.fields.is_empty() {
                let _ = writeln!(out, "{pad}{cname}::{name} => {{");
            } else {
                let mut pats = Vec::with_capacity(variant.fields.len());
                for (bname, field) in bindings.iter().zip(variant.fields.iter()) {
                    if bname == "_" {
                        pats.push(format!("{}: _", field.name));
                    } else {
                        st.scalar_muts.remove(bname.as_str());
                        st.ref_records.remove(bname.as_str());
                        st.locals.insert(bname.clone(), field.ty.clone());
                        pats.push(format!("{}: {bname}", field.name));
                    }
                }
                let _ = writeln!(out, "{pad}{cname}::{name} {{ {} }} => {{", pats.join(", "));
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

pub fn emit_rs_match(
    out: &mut String,
    scrutinee: &Expr,
    arms: &[MatchArm],
    indent: usize,
    ctx: &EmitContext,
    st: &mut RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let scr_ty = rs_resolve_expr_ty(scrutinee, ctx, &st.locals)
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
            let rhs = emit_rs_expr(value, ty.as_ref(), ctx, st, uses)?;
            if let Some(t) = ty {
                let t_rs = rs_type(t, ctx, uses)?;
                let _ = writeln!(out, "{pad}let {m}{name}: {t_rs} = {rhs};");
                st.scalar_muts.remove(name.as_str());
                st.ref_records.remove(name.as_str());
                st.locals.insert(name.clone(), t.clone());
            } else {
                let inferred = rs_resolve_expr_ty(value, ctx, &st.locals)
                    .ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?;
                let _ = rs_type(&inferred, ctx, uses)?;
                let _ = writeln!(out, "{pad}let {m}{name} = {rhs};");
                st.scalar_muts.remove(name.as_str());
                st.ref_records.remove(name.as_str());
                st.locals.insert(name.clone(), inferred);
            }
        }
        Stmt::Assign { target, value, .. } => {
            let target_ty = rs_resolve_expr_ty(target, ctx, &st.locals);
            let lhs = match target {
                Expr::Var(v, _) if st.ref_records.contains(v.as_str()) => format!("*{v}"),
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
        Stmt::Return { value, .. } => match value {
            Some(e) => {
                let _ = writeln!(out, "{pad}return {};", emit_rs_expr(e, Some(st.ret_ty), ctx, st, uses)?);
            }
            None => {
                let _ = writeln!(out, "{pad}return;");
            }
        },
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
    let mut params = Vec::with_capacity(f.sig.params.len());
    let mut state = RsFnState {
        scalar_muts: BTreeSet::new(),
        ref_records: BTreeSet::new(),
        locals: BTreeMap::new(),
        ret_ty: &f.sig.ret,
    };
    for p in &f.sig.params {
        let t = rs_type(&p.ty, ctx, uses)?;
        let is_rec = ctx.is_record_type(&p.ty);
        state.locals.insert(p.name.clone(), p.ty.clone());
        match (p.mode, is_rec) {
            (ParamMode::Edit, true) => {
                state.ref_records.insert(p.name.as_str());
                params.push(format!("{}: &mut {t}", p.name));
            }
            (ParamMode::Edit, false) => {
                state.scalar_muts.insert(p.name.as_str());
                params.push(format!("{}: &mut {t}", p.name));
            }
            (ParamMode::Read, true) => {
                state.ref_records.insert(p.name.as_str());
                params.push(format!("{}: &{t}", p.name));
            }
            _ => params.push(format!("{}: {t}", p.name)),
        }
    }
    let ret = rs_type(&f.sig.ret, ctx, uses)?;
    let _ = writeln!(out, "pub fn {}({}) -> {ret} {{", f.sig.name, params.join(", "));
    for s in &f.body {
        emit_rs_stmt(out, s, 4, ctx, &mut state, uses)?;
    }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit(module: &Module, ctx: &EmitContext) -> Result<String, EmitError> {
    let mut uses = RsUses::default();
    let mut body = String::new();
    for item in &module.items {
        match item {
            Item::Unit(u) => {
                let _ = writeln!(body, "pub type {} = {};", u.name, rs_type(&u.base, ctx, &mut uses)?);
            }
            Item::Record(r) => {
                check_not_must(r, TARGET)?;
                let _ = writeln!(body, "#[derive(Debug, Clone, PartialEq)]\npub struct {} {{", r.name);
                for f in &r.fields {
                    let _ = writeln!(body, "    pub {}: {},", f.name, rs_type(&f.ty, ctx, &mut uses)?);
                }
                body.push_str("}\n\n");
            }
            Item::Choice(c) => {
                let _ = writeln!(body, "#[derive(Debug, Clone, PartialEq)]\npub enum {} {{", c.name);
                for v in &c.variants {
                    if v.fields.is_empty() {
                        let _ = writeln!(body, "    {},", v.name);
                    } else {
                        let mut fs = Vec::with_capacity(v.fields.len());
                        for f in &v.fields {
                            fs.push(format!("{}: {}", f.name, rs_type(&f.ty, ctx, &mut uses)?));
                        }
                        let _ = writeln!(body, "    {} {{ {} }},", v.name, fs.join(", "));
                    }
                }
                body.push_str("}\n\n");
            }
            Item::Fn(f) => emit_rs_fn(&mut body, f, ctx, &mut uses)?,
            Item::ExternFn(sig) => {
                return Err(unsupported(TARGET, format!("extern function `{}`", sig.name)));
            }
            Item::Interface(i) => return Err(unsupported(TARGET, format!("interface `{}`", i.name))),
        }
    }
    let mut out = String::with_capacity(body.len() + 512);
    emit_rs_preamble(&mut out, &uses);
    out.push_str(&body);
    Ok(out)
}
