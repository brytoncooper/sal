use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

#[path = "js_expr.rs"]
mod js_expr;

#[path = "js_runtime.rs"]
mod js_runtime;

#[path = "js_p111.rs"]
mod js_p111;

use super::contracts::{lower_fn_contracts, stmts_always_returns};
use super::{EmitContext, EmitError, choice_has_payload, unsupported};
use js_runtime::{emit_js_ensures_checks, emit_js_entry_contracts, emit_js_return, js_ident};
use js_expr::emit_js_expr;
use js_runtime::{
    TARGET, emit_js_preamble, is_composite_ty, is_fresh_ctor,
    module_uses_decimal_anywhere, validate_js_type,
};
use sal_core::ast::{
    ChoiceDecl, Expr, FnDecl, Item, MatchArm, ParamMode, Pattern, Stmt, TypeExpr,
};

pub struct JsFnState<'a> {
    ctx: &'a EmitContext,
    ret_ty: &'a TypeExpr,
    edit_params: BTreeSet<String>,
    locals: BTreeMap<String, TypeExpr>,
    ensures: &'a [Expr],
    result_name: &'a str,
    match_seq: usize,
    /// Enclosing loops; loop `d` is labelled `sal_loop{d}` so `break` escapes a `switch`.
    loop_depth: usize,
}

fn emit_js_choice_match(
    out: &mut String,
    choice: &ChoiceDecl,
    scr_var: &str,
    arms: &[MatchArm],
    indent: usize,
    st: &mut JsFnState<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let arm_pad = " ".repeat(indent + 2);
    let body_pad = " ".repeat(indent + 4);
    let _ = writeln!(out, "{pad}switch ({scr_var}.tag) {{");
    for arm in arms {
        let saved = st.locals.clone();
        match &arm.pattern {
            Pattern::Variant { name, bindings } => {
                let Some(variant) = choice.variants.iter().find(|v| v.name == *name) else {
                    return Err(unsupported(TARGET, format!("unknown variant `{name}`")));
                };
                if bindings.len() != variant.fields.len() {
                    return Err(unsupported(TARGET, format!("variant `{name}` binding arity mismatch")));
                }
                let _ = writeln!(out, "{arm_pad}case {name:?}: {{");
                for (bname, field) in bindings.iter().zip(&variant.fields) {
                    validate_js_type(&field.ty, st.ctx)?;
                    if bname != "_" {
                        let fname = js_ident(&field.name);
                        let access = if is_composite_ty(&field.ty, st.ctx) {
                            format!("salClone({scr_var}.{fname})")
                        } else {
                            format!("{scr_var}.{fname}")
                        };
                        let _ = writeln!(out, "{body_pad}const {} = {access};", js_ident(bname));
                        st.locals.insert(bname.clone(), field.ty.clone());
                    }
                }
            }
            Pattern::Wildcard => {
                let _ = writeln!(out, "{arm_pad}default: {{");
            }
            _ => return Err(unsupported(TARGET, "non-variant pattern in choice match")),
        }
        for s in &arm.body {
            emit_js_stmt(out, s, indent + 4, st)?;
        }
        let _ = writeln!(out, "{body_pad}break;\n{arm_pad}}}");
        st.locals = saved;
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

pub fn emit_js_match(
    out: &mut String,
    scrutinee: &Expr,
    arms: &[MatchArm],
    indent: usize,
    st: &mut JsFnState<'_>,
) -> Result<(), EmitError> {
    let scr_ty = st.ctx.infer_expr_type(scrutinee, &st.locals)
        .ok_or_else(|| unsupported(TARGET, "match on untyped scrutinee"))?;
    validate_js_type(&scr_ty, st.ctx)?;
    let scr_js = emit_js_expr(scrutinee, Some(&scr_ty), st.ctx, &st.locals)?;
    let id = st.match_seq;
    st.match_seq += 1;
    let scr_var = format!("__m{id}");
    let pad = " ".repeat(indent);
    let _ = writeln!(out, "{pad}const {scr_var} = {scr_js};");

    if let TypeExpr::Named(cname) = st.ctx.resolve_base(&scr_ty)
        && let Some(choice) = st.ctx.choices.get(cname)
    {
        return emit_js_choice_match(out, choice, &scr_var, arms, indent, st);
    }

    let is_int = st.ctx.int_width(&scr_ty).is_some();
    let is_bool = matches!(st.ctx.resolve_base(&scr_ty), TypeExpr::Named(n) if n == "Bool");
    if !is_int && !is_bool {
        return Err(unsupported(TARGET, format!("match on `{scr_ty}`")));
    }

    let arm_pad = " ".repeat(indent + 2);
    let body_pad = " ".repeat(indent + 4);
    let _ = writeln!(out, "{pad}switch ({scr_var}) {{");
    for arm in arms {
        let saved = st.locals.clone();
        match &arm.pattern {
            Pattern::Int(n) => {
                let _ = writeln!(out, "{arm_pad}case {n}n: {{");
            }
            Pattern::Bool(b) => {
                let _ = writeln!(out, "{arm_pad}case {b}: {{");
            }
            Pattern::Wildcard => {
                let _ = writeln!(out, "{arm_pad}default: {{");
            }
            Pattern::Variant { name, .. } => {
                return Err(unsupported(TARGET, format!("variant pattern `{name}` on scalar match")));
            }
        }
        for s in &arm.body {
            emit_js_stmt(out, s, indent + 4, st)?;
        }
        let _ = writeln!(out, "{body_pad}break;\n{arm_pad}}}");
        st.locals = saved;
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

fn emit_js_stmt(
    out: &mut String,
    stmt: &Stmt,
    indent: usize,
    st: &mut JsFnState<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        Stmt::Let { mutable, name, ty, value, .. } => {
            if let Some(t) = ty {
                validate_js_type(t, st.ctx)?;
            }
            let var_ty = match ty {
                Some(t) => t.clone(),
                None => {
                    let inferred = st.ctx.infer_expr_type(value, &st.locals)
                        .ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?;
                    validate_js_type(&inferred, st.ctx)?;
                    inferred
                }
            };
            let mut rhs = emit_js_expr(value, Some(&var_ty), st.ctx, &st.locals)?;
            if is_composite_ty(&var_ty, st.ctx) && !is_fresh_ctor(value, st.ctx) {
                rhs = format!("salClone({rhs})");
            }
            if name == "_" {
                let _ = writeln!(out, "{pad}void ({rhs});");
            } else {
                let kw = if *mutable { "let" } else { "const" };
                let _ = writeln!(out, "{pad}{kw} {} = {rhs};", js_ident(name));
                st.locals.insert(name.clone(), var_ty);
            }
        }
        Stmt::Assign { target, value, .. } => {
            let target_ty = st.ctx.infer_expr_type(target, &st.locals);
            let mut rhs = emit_js_expr(value, target_ty.as_ref(), st.ctx, &st.locals)?;
            if target_ty.as_ref().is_some_and(|t| is_composite_ty(t, st.ctx))
                && !is_fresh_ctor(value, st.ctx)
            {
                rhs = format!("salClone({rhs})");
            }
            if let Expr::Var(v, _) = target
                && st.edit_params.contains(v)
            {
                let _ = writeln!(out, "{pad}salAssignObj({}, {rhs});", js_ident(v));
            } else {
                let lhs = emit_js_expr(target, None, st.ctx, &st.locals)?;
                let _ = writeln!(out, "{pad}{lhs} = {rhs};");
            }
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let b = TypeExpr::named("Bool");
            let c = emit_js_expr(cond, Some(&b), st.ctx, &st.locals)?;
            let _ = writeln!(out, "{pad}if ({c}) {{");
            let saved = st.locals.clone();
            for s in then_body {
                emit_js_stmt(out, s, indent + 2, st)?;
            }
            st.locals = saved.clone();
            if !else_body.is_empty() {
                let _ = writeln!(out, "{pad}}} else {{");
                for s in else_body {
                    emit_js_stmt(out, s, indent + 2, st)?;
                }
                st.locals = saved;
            }
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::ForRange { .. } => return Err(unsupported(TARGET, "`for` range without an integer type")),
        Stmt::Break(_) | Stmt::Continue(_) => {
            let depth = st.loop_depth.checked_sub(1).ok_or_else(|| unsupported(TARGET, "`break` / `continue` outside a loop"))?;
            let kw = if matches!(stmt, Stmt::Break(_)) { "break" } else { "continue" };
            let _ = writeln!(out, "{pad}{kw} sal_loop{depth};");
        }
        Stmt::While { cond, body, .. } => {
            let b = TypeExpr::named("Bool");
            let c = emit_js_expr(cond, Some(&b), st.ctx, &st.locals)?;
            let _ = writeln!(out, "{pad}sal_loop{}: while ({c}) {{", st.loop_depth);
            let saved = st.locals.clone();
            st.loop_depth += 1;
            for s in body {
                emit_js_stmt(out, s, indent + 2, st)?;
            }
            st.loop_depth -= 1;
            st.locals = saved;
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::Match { scrutinee, arms, .. } => emit_js_match(out, scrutinee, arms, indent, st)?,
        Stmt::Return { value, .. } => {
            emit_js_return(out, value.as_ref(), indent, st)?;
        }
        Stmt::Expr { expr, .. } => {
            let v = emit_js_expr(expr, None, st.ctx, &st.locals)?;
            let _ = writeln!(out, "{pad}{v};");
        }
    }
    Ok(())
}

pub fn emit_js_fn(out: &mut String, f: &FnDecl, ctx: &EmitContext) -> Result<(), EmitError> {
    // @sace-calls lower_fn_contracts
    // @sace-calls stmts_always_returns
    let lc = lower_fn_contracts(f, "sal_old_", "sal_res");
    let mut locals = BTreeMap::new();
    let mut edit_params = BTreeSet::new();
    let mut params = Vec::with_capacity(f.sig.params.len());
    let mut clone_on_entry = Vec::new();
    for p in &f.sig.params {
        let pname = js_ident(&p.name);
        if p.mode == ParamMode::Edit {
            edit_params.insert(p.name.clone());
        } else if is_composite_ty(&p.ty, ctx) {
            clone_on_entry.push(pname.clone());
        }
        locals.insert(p.name.clone(), p.ty.clone());
        params.push(pname);
    }
    let _ = writeln!(
        out,
        "export function {}({}) {{",
        js_ident(&f.sig.name),
        params.join(", ")
    );
    for pname in clone_on_entry {
        let _ = writeln!(out, "  {pname} = salClone({pname});");
    }
    let mut st = JsFnState {
        ctx,
        ret_ty: &f.sig.ret,
        edit_params,
        locals,
        ensures: &lc.ensures,
        result_name: &lc.result_name,
        match_seq: 0,
        loop_depth: 0,
    };
    if !lc.requires.is_empty() || !lc.old_bindings.is_empty() {
        emit_js_entry_contracts(out, &lc, &mut st)?;
    }
    for s in &f.body {
        emit_js_stmt(out, s, 2, &mut st)?;
    }
    if matches!(ctx.resolve_base(&f.sig.ret), TypeExpr::Named(n) if n == "Unit")
        && !lc.ensures.is_empty()
        && !stmts_always_returns(&f.body)
    {
        emit_js_ensures_checks(out, &lc.ensures, 2, ctx, &st.locals)?;
    }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit_js_choice(out: &mut String, c: &ChoiceDecl, ctx: &EmitContext) -> Result<(), EmitError> {
    let mut entries = Vec::with_capacity(c.variants.len());
    for v in &c.variants {
        for field in &v.fields {
            validate_js_type(&field.ty, ctx)?;
        }
        let vkey = js_ident(&v.name);
        if v.fields.is_empty() {
            entries.push(format!("  {vkey}: Object.freeze({{ tag: {:?} }})", v.name));
        } else {
            let pnames: Vec<String> = v.fields.iter().map(|f| js_ident(&f.name)).collect();
            let fassigns: Vec<String> = v
                .fields
                .iter()
                .map(|f| {
                    let fname = js_ident(&f.name);
                    if is_composite_ty(&f.ty, ctx) {
                        format!("{fname}: salClone({fname})")
                    } else {
                        fname
                    }
                })
                .collect();
            entries.push(format!(
                "  {vkey}: ({}) => ({{ tag: {:?}, {} }})",
                pnames.join(", "),
                v.name,
                fassigns.join(", ")
            ));
        }
    }
    let _ = writeln!(
        out,
        "export const {} = Object.freeze({{\n{}\n}});\n",
        js_ident(&c.name),
        entries.join(",\n")
    );
    Ok(())
}

pub fn emit(items: &[&Item], ctx: &EmitContext) -> Result<String, EmitError> {
    // Check signatures before emitting callers so unsupported parameters are
    // diagnosed consistently even when a caller sorts before its callee.
    for &item in items {
        if let Item::Fn(f) = item {
            validate_js_type(&f.sig.ret, ctx)?;
            for p in &f.sig.params {
                validate_js_type(&p.ty, ctx)?;
                if p.mode == ParamMode::Edit && !is_composite_ty(&p.ty, ctx) {
                    return Err(unsupported(TARGET, format!("scalar `edit` parameter `{}`", p.name)));
                }
            }
        }
    }

    let mut out = String::new();
    out.push_str("// Generated by SAL Stage 0 — Browser ES2022 (exact BigInt + Decimal128 + MVS)\n\n");
    let has_runtime = items.iter().copied().any(|i| {
        matches!(i, Item::Fn(_))
            || matches!(i, Item::Choice(c) if choice_has_payload(c))
    });
    let use_decimal = module_uses_decimal_anywhere(items, ctx);
    emit_js_preamble(&mut out, has_runtime, use_decimal);

    for &item in items {
        match item {
            Item::Unit(u) => validate_js_type(&u.base, ctx)?,
            Item::Record(r) => {
                for f in &r.fields {
                    validate_js_type(&f.ty, ctx)?;
                }
            }
            Item::Choice(c) => emit_js_choice(&mut out, c, ctx)?,
            Item::Fn(f) => emit_js_fn(&mut out, f, ctx)?,
            Item::ExternFn(sig) => return Err(unsupported(TARGET, format!("extern function `{}`", sig.name))),
            // Tests run only in the interpreter; targets never emit them.
            Item::Test(_) => {}
            Item::Interface(i) => return Err(unsupported(TARGET, format!("interface `{}`", i.name))),
        }
    }
    Ok(out)
}
