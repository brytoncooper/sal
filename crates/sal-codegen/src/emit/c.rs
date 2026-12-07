#[path = "c_expr.rs"]
mod c_expr;

#[path = "c_ops.rs"]
mod c_ops;

#[path = "c_runtime.rs"]
mod c_runtime;

use super::{EmitContext, EmitError, check_not_must, unsupported};
use c_expr::{
    CFnState, TARGET, c_choice_has_payload, c_decl, c_infer_type, c_int_width_of, c_type,
    emit_c_expr,
};
use super::order::types_in_dependency_order;
use c_ops::c_int_lit_typed;
use c_runtime::{CUses, emit_c_preamble};
use sal_core::ast::{
    ChoiceDecl, Expr, FnDecl, FnSig, Item, MatchArm, ParamMode, Pattern, Stmt, TypeExpr,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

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
        parts.push(match (p.mode, is_rec) {
            (ParamMode::Edit, _) => format!("{t} *restrict {}", p.name),
            (ParamMode::Read, true) => format!("const {t} *restrict {}", p.name),
            _ => format!("{t} {}", p.name),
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
    let scr_base = ctx.resolve_base(scr_ty);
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
            let lit = c_int_lit_typed(*n, c_int_width_of(Some(scr_ty), ctx))?;
            let _ = writeln!(out, "{pad}case {lit}: {{");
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
            if c_choice_has_payload(ch) {
                let _ = writeln!(out, "{pad}case {cname}_TAG_{name}: {{");
                for (bname, field) in bindings.iter().zip(variant.fields.iter()) {
                    if bname == "_" {
                        continue;
                    }
                    st.record_ptrs.remove(bname.as_str());
                    st.scalar_ptrs.remove(bname.as_str());
                    st.locals.insert(bname.clone(), field.ty.clone());
                    let decl = c_decl(&field.ty, bname, ctx, uses)?;
                    if matches!(ctx.resolve_base(&field.ty), TypeExpr::Array { .. }) {
                        uses.uses_memcpy = true;
                        let _ = writeln!(
                            out,
                            "{inner_pad}{decl}; memcpy({bname}, {tmp}.data.{name}.{}, sizeof({bname})); (void){bname};",
                            field.name
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "{inner_pad}{decl} = {tmp}.data.{name}.{}; (void){bname};",
                            field.name
                        );
                    }
                }
            } else {
                let _ = writeln!(out, "{pad}case {cname}_{name}: {{");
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
    let scr_ty = c_infer_type(scrutinee, ctx, &st.locals)
        .ok_or_else(|| unsupported(TARGET, "match on unknown scrutinee type"))?;
    let scr_c = c_type(&scr_ty, ctx, uses)?;
    let scr_expr = emit_c_expr(scrutinee, Some(&scr_ty), ctx, st, uses)?;
    let tmp = format!("sal_m{}", st.tmp_counter);
    st.tmp_counter += 1;
    let _ = writeln!(out, "{pad}{scr_c} {tmp} = {scr_expr};");
    let scr_base = ctx.resolve_base(&scr_ty);
    let sw_expr = match scr_base {
        TypeExpr::Named(n) if n == "Bool" => format!("(int)({tmp})"),
        TypeExpr::Named(n)
            if ctx.choices.get(n).is_some_and(c_choice_has_payload) =>
        {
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
        uses.uses_abort = true;
        let _ = writeln!(out, "{pad}    default: abort();");
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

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
                None => c_infer_type(value, ctx, &st.locals)
                    .ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?,
            };
            let decl = c_decl(&var_ty, name, ctx, uses)?;
            let _ = writeln!(out, "{pad}{decl} = {rhs};");
            st.record_ptrs.remove(name.as_str());
            st.scalar_ptrs.remove(name.as_str());
            st.locals.insert(name.clone(), var_ty);
        }
        Stmt::Assign { target, value, .. } => {
            let target_ty = c_infer_type(target, ctx, &st.locals);
            let lhs = emit_c_expr(target, None, ctx, st, uses)?;
            let rhs = emit_c_expr(value, target_ty.as_ref(), ctx, st, uses)?;
            let _ = writeln!(out, "{pad}{lhs} = {rhs};");
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let bt = TypeExpr::named("Bool");
            let _ = writeln!(out, "{pad}if ({}) {{", emit_c_expr(cond, Some(&bt), ctx, st, uses)?);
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
            let _ = writeln!(out, "{pad}while ({}) {{", emit_c_expr(cond, Some(&bt), ctx, st, uses)?);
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
        Stmt::Return { value, .. } => match value {
            Some(e) => {
                let _ = writeln!(out, "{pad}return {};", emit_c_expr(e, Some(st.ret_ty), ctx, st, uses)?);
            }
            None => {
                let _ = writeln!(out, "{pad}return;");
            }
        },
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
    if !c_choice_has_payload(c) {
        let _ = writeln!(out, "typedef enum {{");
        for v in &c.variants {
            let _ = writeln!(out, "    {}_{},", c.name, v.name);
        }
        let _ = writeln!(out, "}} {};\n", c.name);
        return Ok(());
    }
    let _ = writeln!(out, "typedef enum {{");
    for (idx, v) in c.variants.iter().enumerate() {
        let _ = writeln!(out, "    {}_TAG_{} = {idx},", c.name, v.name);
    }
    let _ = writeln!(out, "}} {}_Tag;\n", c.name);
    let _ = writeln!(out, "typedef struct {{\n    {}_Tag tag;\n    union {{", c.name);
    for v in &c.variants {
        if v.fields.is_empty() {
            continue;
        }
        let _ = writeln!(out, "        struct {{");
        for f in &v.fields {
            let _ = writeln!(out, "            {};", c_decl(&f.ty, &f.name, ctx, uses)?);
        }
        let _ = writeln!(out, "        }} {};", v.name);
    }
    let _ = writeln!(out, "    }} data;\n}} {};\n", c.name);
    Ok(())
}

fn emit_c_fn(
    out: &mut String,
    f: &FnDecl,
    ctx: &EmitContext,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    let ret = c_type(&f.sig.ret, ctx, uses)?;
    let params = c_param_list(&f.sig, ctx, uses)?;
    let mut state = CFnState {
        record_ptrs: BTreeSet::new(),
        scalar_ptrs: BTreeSet::new(),
        locals: BTreeMap::new(),
        ret_ty: &f.sig.ret,
        tmp_counter: 0,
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
    let _ = writeln!(out, "{ret} {}({params}) {{", f.sig.name);
    for s in &f.body {
        emit_c_stmt(out, s, 4, ctx, &mut state, uses)?;
    }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit(items: &[&Item], ctx: &EmitContext) -> Result<String, EmitError> {
    if let Some(Item::Interface(i)) = items.iter().copied().find(|i| matches!(i, Item::Interface(_))) {
        return Err(unsupported(TARGET, format!("interface `{}`", i.name)));
    }
    let mut uses = CUses::default();
    let mut body = String::new();
    // @sace-calls types_in_dependency_order
    for item in types_in_dependency_order(items, TARGET)? {
        match item {
            Item::Unit(u) => {
                let base = c_type(&u.base, ctx, &mut uses)?;
                let _ = writeln!(body, "typedef {base} {}; /* compile-time unit erased */", u.name);
            }
            Item::Record(r) => {
                check_not_must(r, TARGET)?;
                let _ = writeln!(body, "typedef struct {{");
                if r.fields.is_empty() { body.push_str("    uint8_t _empty;\n"); }
                for f in &r.fields {
                    let _ = writeln!(body, "    {};", c_decl(&f.ty, &f.name, ctx, &mut uses)?);
                }
                let _ = writeln!(body, "}} {};\n", r.name);
            }
            Item::Choice(c) => emit_c_choice(&mut body, c, ctx, &mut uses)?,
            _ => {}
        }
    }
    for &item in items {
        if let Item::ExternFn(sig) = item {
            let (ret, params) = (c_type(&sig.ret, ctx, &mut uses)?, c_param_list(sig, ctx, &mut uses)?);
            let _ = writeln!(body, "extern {ret} {}({params});\n", sig.name);
        } else if let Item::Fn(f) = item {
            let (ret, params) = (c_type(&f.sig.ret, ctx, &mut uses)?, c_param_list(&f.sig, ctx, &mut uses)?);
            let _ = writeln!(body, "{ret} {}({params});", f.sig.name);
        }
    }
    for &item in items {
        if let Item::Fn(f) = item { emit_c_fn(&mut body, f, ctx, &mut uses)?; }
    }
    let mut out = String::with_capacity(body.len() + 512);
    emit_c_preamble(&mut out, &uses);
    out.push_str(&body);
    Ok(out)
}
