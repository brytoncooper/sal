#[path = "c_expr.rs"]
mod c_expr;

#[path = "c_ops.rs"]
mod c_ops;

#[path = "c_runtime.rs"]
mod c_runtime;

use super::contracts::{lower_fn_contracts, stmts_always_returns};
use super::order::types_in_dependency_order;
use super::{EmitContext, EmitError, choice_has_payload, unsupported};
use c_expr::{
    CFnState, TARGET, c_decl, c_type, emit_c_contract_checks, emit_c_entry_contracts, emit_c_expr,
    emit_c_return, strip_outer_parens,
};
use c_ops::{c_ident, c_int_lit_typed};
use c_runtime::{CUses, emit_c_preamble};
use sal_core::ast::{
    ChoiceDecl, Expr, FnDecl, FnSig, Item, MatchArm, ParamMode, Pattern, Stmt, TypeExpr,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CEmitOptions {
    pub emit_header: bool,
    pub fault_flag: bool,
}

fn c_param_list(sig: &FnSig, ctx: &EmitContext, uses: &mut CUses) -> Result<String, EmitError> {
    if sig.params.is_empty() {
        return Ok("void".to_string());
    }
    let mut parts = Vec::with_capacity(sig.params.len());
    for p in &sig.params {
        if matches!(ctx.resolve_base(&p.ty), TypeExpr::Array { .. }) {
            let decl = c_decl(&p.ty, &p.name, ctx, uses)?;
            parts.push(if p.mode == ParamMode::Read { format!("const {decl}") } else { decl });
            continue;
        }
        let t = c_type(&p.ty, ctx, uses)?;
        let is_rec = ctx.is_record_type(&p.ty);
        let pname = c_ident(&p.name);
        parts.push(match (p.mode, is_rec) {
            (ParamMode::Edit, _) => format!("{t} *restrict {pname}"),
            (ParamMode::Read, true) => format!("const {t} *restrict {pname}"),
            _ => format!("{t} {pname}"),
        });
    }
    Ok(parts.join(", "))
}

fn emit_c_match_arm(
    out: &mut String,
    arm: &MatchArm,
    scr: (&str, &TypeExpr),
    indent: usize,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
) -> Result<bool, EmitError> {
    let (tmp, scr_ty) = scr;
    let pad = " ".repeat(indent);
    let inner_pad = " ".repeat(indent + 4);
    let saved_locals = st.locals.clone();
    let saved_r = st.record_ptrs.clone();
    let saved_s = st.scalar_ptrs.clone();
    let mut is_wildcard = false;

    match &arm.pattern {
        Pattern::Wildcard => {
            is_wildcard = true;
            let _ = writeln!(out, "{pad}default: {{");
        }
        Pattern::Bool(b) => {
            let _ = writeln!(out, "{pad}case {}: {{", i32::from(*b));
        }
        Pattern::Int(n) => {
            let lit = c_int_lit_typed(*n, ctx.int_width(scr_ty))?;
            let _ = writeln!(out, "{pad}case {lit}: {{");
        }
        Pattern::Variant { name, bindings } => {
            let (ch, variant) = ctx.resolve_variant_pattern(scr_ty, name, TARGET)?;
            let cname = c_ident(&ch.name);
            let vname = c_ident(name);
            if choice_has_payload(ch) {
                let _ = writeln!(out, "{pad}case {cname}_TAG_{vname}: {{");
                for (bname, field) in bindings.iter().zip(variant.fields.iter()) {
                    if bname == "_" {
                        continue;
                    }
                    st.record_ptrs.remove(bname.as_str());
                    st.scalar_ptrs.remove(bname.as_str());
                    st.locals.insert(bname.clone(), field.ty.clone());
                    let decl = c_decl(&field.ty, bname, ctx, uses)?;
                    let cb = c_ident(bname);
                    let cf = c_ident(&field.name);
                    if matches!(ctx.resolve_base(&field.ty), TypeExpr::Array { .. }) {
                        uses.uses_memcpy = true;
                        let _ = writeln!(
                            out,
                            "{inner_pad}{decl}; memcpy({cb}, {tmp}.data.{vname}.{cf}, sizeof({cb})); (void){cb};"
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "{inner_pad}{decl} = {tmp}.data.{vname}.{cf}; (void){cb};"
                        );
                    }
                }
            } else {
                let _ = writeln!(out, "{pad}case {cname}_{vname}: {{");
            }
        }
    }

    for s in &arm.body {
        emit_c_stmt(out, s, indent + 4, ctx, st, uses)?;
    }
    st.locals = saved_locals;
    st.record_ptrs = saved_r;
    st.scalar_ptrs = saved_s;
    if !matches!(arm.body.last(), Some(Stmt::Return { .. })) {
        let _ = writeln!(out, "{inner_pad}break;");
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(is_wildcard)
}

pub fn emit_c_match(
    out: &mut String,
    scrutinee: &Expr,
    arms: &[MatchArm],
    indent: usize,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let scr_ty = ctx
        .infer_expr_type(scrutinee, &st.locals)
        .ok_or_else(|| unsupported(TARGET, "match on unknown scrutinee type"))?;
    let scr_c = c_type(&scr_ty, ctx, uses)?;
    let scr_expr = emit_c_expr(scrutinee, Some(&scr_ty), ctx, st, uses)?;
    let tmp = format!("sal_m{}", st.tmp_counter);
    st.tmp_counter += 1;
    let _ = writeln!(out, "{pad}{scr_c} {tmp} = {scr_expr};");
    let sw_expr = match ctx.resolve_base(&scr_ty) {
        TypeExpr::Named(n) if n == "Bool" => format!("(int)({tmp})"),
        TypeExpr::Named(n) if ctx.choices.get(n).is_some_and(choice_has_payload) => {
            format!("{tmp}.tag")
        }
        _ => tmp.clone(),
    };
    let _ = writeln!(out, "{pad}switch ({sw_expr}) {{");
    let mut has_wildcard = false;
    for arm in arms {
        if emit_c_match_arm(out, arm, (&tmp, &scr_ty), indent + 4, ctx, st, uses)? {
            has_wildcard = true;
        }
    }
    if !has_wildcard {
        if uses.fault_flag {
            let ret_c = c_type(st.ret_ty, ctx, uses)?;
            if ret_c == "void" {
                let _ = writeln!(out, "{pad}    default: {{ sal_fault = 1; sal_fault_code = 4; return; }}");
            } else {
                let _ = writeln!(
                    out,
                    "{pad}    default: {{ sal_fault = 1; sal_fault_code = 4; return ({ret_c}){{0}}; }}"
                );
            }
        } else {
            uses.uses_abort = true;
            let _ = writeln!(out, "{pad}    default: abort();");
        }
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

// @sace-calls strip_outer_parens emit_c_return
fn emit_c_stmt(
    out: &mut String,
    stmt: &Stmt,
    indent: usize,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        Stmt::Let { name, ty, value, .. } => {
            if let Some(t) = ty {
                let _ = c_decl(t, name, ctx, uses)?;
            }
            let rhs = emit_c_expr(value, ty.as_ref(), ctx, st, uses)?;
            let var_ty = match ty {
                Some(t) => t.clone(),
                None => ctx
                    .infer_expr_type(value, &st.locals)
                    .ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?,
            };
            let decl = c_decl(&var_ty, name, ctx, uses)?;
            let _ = writeln!(out, "{pad}{decl} = {rhs};");
            st.record_ptrs.remove(name.as_str());
            st.scalar_ptrs.remove(name.as_str());
            st.locals.insert(name.clone(), var_ty);
        }
        Stmt::Assign { target, value, .. } => {
            let target_ty = ctx.infer_expr_type(target, &st.locals);
            let lhs = emit_c_expr(target, None, ctx, st, uses)?;
            let rhs = emit_c_expr(value, target_ty.as_ref(), ctx, st, uses)?;
            let _ = writeln!(out, "{pad}{lhs} = {rhs};");
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let bt = TypeExpr::named("Bool");
            let c = emit_c_expr(cond, Some(&bt), ctx, st, uses)?;
            let _ = writeln!(out, "{pad}if ({}) {{", strip_outer_parens(&c));
            let saved_l = st.locals.clone();
            let saved_r = st.record_ptrs.clone();
            let saved_s = st.scalar_ptrs.clone();
            for s in then_body {
                emit_c_stmt(out, s, indent + 4, ctx, st, uses)?;
            }
            st.locals = saved_l.clone();
            st.record_ptrs = saved_r.clone();
            st.scalar_ptrs = saved_s.clone();
            if !else_body.is_empty() {
                let _ = writeln!(out, "{pad}}} else {{");
                for s in else_body {
                    emit_c_stmt(out, s, indent + 4, ctx, st, uses)?;
                }
                st.locals = saved_l;
                st.record_ptrs = saved_r;
                st.scalar_ptrs = saved_s;
            }
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::While { cond, body, .. } => {
            let bt = TypeExpr::named("Bool");
            let c = emit_c_expr(cond, Some(&bt), ctx, st, uses)?;
            let _ = writeln!(out, "{pad}while ({}) {{", strip_outer_parens(&c));
            let saved_l = st.locals.clone();
            let saved_r = st.record_ptrs.clone();
            let saved_s = st.scalar_ptrs.clone();
            for s in body {
                emit_c_stmt(out, s, indent + 4, ctx, st, uses)?;
            }
            st.locals = saved_l;
            st.record_ptrs = saved_r;
            st.scalar_ptrs = saved_s;
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::Return { value, .. } => {
            emit_c_return(out, value.as_ref(), indent, ctx, st, uses)?;
        }
        Stmt::Expr { expr, .. } => {
            let _ = writeln!(out, "{pad}{};", emit_c_expr(expr, None, ctx, st, uses)?);
        }
        Stmt::Match { scrutinee, arms, .. } => {
            emit_c_match(out, scrutinee, arms, indent, ctx, st, uses)?;
        }
    }
    Ok(())
}

fn emit_c_choice(
    out: &mut String,
    c: &ChoiceDecl,
    ctx: &EmitContext,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    let cname = c_ident(&c.name);
    if !choice_has_payload(c) {
        let _ = writeln!(out, "typedef enum {{");
        for v in &c.variants {
            let _ = writeln!(out, "    {cname}_{},", c_ident(&v.name));
        }
        let _ = writeln!(out, "}} {cname};\n");
        return Ok(());
    }
    let _ = writeln!(out, "typedef enum {{");
    for (idx, v) in c.variants.iter().enumerate() {
        let _ = writeln!(out, "    {cname}_TAG_{} = {idx},", c_ident(&v.name));
    }
    let _ = writeln!(out, "}} {cname}_Tag;\n");
    let _ = writeln!(out, "typedef struct {{\n    {cname}_Tag tag;\n    union {{");
    for v in &c.variants {
        if v.fields.is_empty() {
            continue;
        }
        let _ = writeln!(out, "        struct {{");
        for f in &v.fields {
            let _ = writeln!(out, "            {};", c_decl(&f.ty, &f.name, ctx, uses)?);
        }
        let _ = writeln!(out, "        }} {};", c_ident(&v.name));
    }
    let _ = writeln!(out, "    }} data;\n}} {cname};\n");
    Ok(())
}

fn emit_c_fn(
    out: &mut String,
    f: &FnDecl,
    ctx: &EmitContext,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    // @sace-calls lower_fn_contracts
    // @sace-calls stmts_always_returns
    let ret = c_type(&f.sig.ret, ctx, uses)?;
    let params = c_param_list(&f.sig, ctx, uses)?;
    let lc = lower_fn_contracts(f, "sal_old_", "sal_res");
    let mut state = CFnState {
        record_ptrs: BTreeSet::new(),
        scalar_ptrs: BTreeSet::new(),
        locals: BTreeMap::new(),
        ret_ty: &f.sig.ret,
        tmp_counter: 0,
        ensures: &lc.ensures,
        result_name: &lc.result_name,
    };
    for p in &f.sig.params {
        state.locals.insert(p.name.clone(), p.ty.clone());
        let is_arr = matches!(ctx.resolve_base(&p.ty), TypeExpr::Array { .. });
        let is_rec = ctx.is_record_type(&p.ty);
        if is_rec && matches!(p.mode, ParamMode::Edit | ParamMode::Read) {
            state.record_ptrs.insert(p.name.as_str());
        } else if !is_rec && !is_arr && p.mode == ParamMode::Edit {
            state.scalar_ptrs.insert(p.name.as_str());
        }
    }
    let _ = writeln!(out, "{ret} {}({params}) {{", c_ident(&f.sig.name));
    if !lc.requires.is_empty() || !lc.old_bindings.is_empty() {
        emit_c_entry_contracts(out, &lc, ctx, &mut state, uses)?;
    }
    for s in &f.body {
        emit_c_stmt(out, s, 4, ctx, &mut state, uses)?;
    }
    if ctx.resolve_base(&f.sig.ret) == &TypeExpr::named("Unit")
        && !lc.ensures.is_empty()
        && !stmts_always_returns(&f.body)
    {
        emit_c_contract_checks(out, &lc.ensures, 4, ctx, &state, uses)?;
    }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit_with_options(
    items: &[&Item],
    ctx: &EmitContext,
    opts: CEmitOptions,
) -> Result<String, EmitError> {
    if let Some(Item::Interface(i)) = items.iter().copied().find(|i| matches!(i, Item::Interface(_))) {
        return Err(unsupported(TARGET, format!("interface `{}`", i.name)));
    }
    let mut uses = CUses {
        fault_flag: opts.fault_flag,
        ..CUses::default()
    };
    let mut body = String::new();
    // @sace-calls types_in_dependency_order
    for item in types_in_dependency_order(items, TARGET)? {
        match item {
            Item::Unit(u) => {
                let base = c_type(&u.base, ctx, &mut uses)?;
                let _ = writeln!(body, "typedef {base} {}; /* compile-time unit erased */", c_ident(&u.name));
            }
            Item::Record(r) => {
                let _ = writeln!(body, "typedef struct {{");
                if r.fields.is_empty() { body.push_str("    uint8_t _empty;\n"); }
                for f in &r.fields {
                    let _ = writeln!(body, "    {};", c_decl(&f.ty, &f.name, ctx, &mut uses)?);
                }
                let _ = writeln!(body, "}} {};\n", c_ident(&r.name));
            }
            Item::Choice(c) => emit_c_choice(&mut body, c, ctx, &mut uses)?,
            _ => {}
        }
    }
    for &item in items {
        if let Item::ExternFn(sig) = item {
            let (ret, params) = (c_type(&sig.ret, ctx, &mut uses)?, c_param_list(sig, ctx, &mut uses)?);
            let _ = writeln!(body, "extern {ret} {}({params});\n", c_ident(&sig.name));
        } else if let Item::Fn(f) = item {
            let (ret, params) = (c_type(&f.sig.ret, ctx, &mut uses)?, c_param_list(&f.sig, ctx, &mut uses)?);
            let _ = writeln!(body, "{ret} {}({params});", c_ident(&f.sig.name));
        }
    }
    if opts.emit_header {
        let mut hdr = String::with_capacity(body.len() + 256);
        hdr.push_str(
            "/* Generated by SAL Stage 0 — C11 public header */\n\
             #pragma once\n\
             #include <stdint.h>\n\
             #include <stdbool.h>\n\n",
        );
        if uses.uses_decimal {
            hdr.push_str(
                "__extension__ typedef __int128 sal_i128;\n\
                 __extension__ typedef unsigned __int128 sal_u128;\n\
                 typedef struct { sal_i128 mantissa; uint8_t scale; } SalDecimal;\n\n",
            );
        }
        if opts.fault_flag {
            hdr.push_str("extern int sal_fault;\nextern int sal_fault_code;\n\n");
        }
        hdr.push_str(&body);
        return Ok(hdr);
    }
    for &item in items {
        if let Item::Fn(f) = item { emit_c_fn(&mut body, f, ctx, &mut uses)?; }
    }
    let mut out = String::with_capacity(body.len() + 512);
    emit_c_preamble(&mut out, &uses);
    out.push_str(&body);
    Ok(out)
}

pub fn emit(items: &[&Item], ctx: &EmitContext) -> Result<String, EmitError> {
    emit_with_options(items, ctx, CEmitOptions::default())
}
