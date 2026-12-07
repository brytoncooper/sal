#[path = "wgsl_rt.rs"]
mod wgsl_rt;

use super::common::const_int_literal;
use super::{EmitContext, EmitError, check_call_aliasing, check_not_must, unsupported};
use sal_core::ast::{
    BinOp, CallArg, Expr, FnDecl, Item, Module, ParamMode, Stmt, TypeExpr, UnaryOp,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use wgsl_rt::{
    WgslHelper, WgslScalar, emit_wgsl_helpers, wgsl_bin_helper, wgsl_cast_expr, wgsl_helper_name,
    wgsl_scalar_name, wgsl_scalar_of, wgsl_scalar_of_name, wgsl_scalar_sal_type,
};

const TARGET: &str = "wgsl";

struct WgslFnState<'a> {
    ptr_params: BTreeSet<&'a str>,
    locals: BTreeMap<String, TypeExpr>,
    ret_ty: &'a TypeExpr,
}

fn wgsl_type(ty: &TypeExpr, ctx: &EmitContext) -> Result<String, EmitError> {
    if let TypeExpr::Named(n) = ty && ctx.units.contains_key(n) {
        return match ctx.resolve_base(ty) {
            TypeExpr::Named(base) if wgsl_scalar_of_name(base).is_some() => Ok(n.clone()),
            other => Err(unsupported(TARGET, format!("unit `{n}` over `{other}`"))),
        };
    }
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => {
            if let Some(scalar) = wgsl_scalar_of_name(n) { return Ok(wgsl_scalar_name(scalar).to_string()); }
            match n.as_str() {
                "Bool" => Ok("bool".to_string()),
                "Unit" => Err(unsupported(TARGET, "Unit value type")),
                other => match ctx.records.get(other) {
                    Some(rec) => { check_not_must(rec, TARGET)?; Ok(other.to_string()) }
                    None if ctx.choices.contains_key(other) => Err(unsupported(TARGET, format!("choice `{other}`"))),
                    None => Err(unsupported(TARGET, format!("type `{other}`"))),
                },
            }
        }
        TypeExpr::Array { elem, size } if *size > 0 => Ok(format!("array<{}, {size}>", wgsl_type(elem, ctx)?)),
        TypeExpr::Array { .. } => Err(unsupported(TARGET, "zero-length Array")),
        TypeExpr::Generic { name, .. } => Err(unsupported(TARGET, format!("generic type `{name}`"))),
    }
}

fn collect_expr_calls<'a>(expr: &'a Expr, out: &mut BTreeSet<&'a str>) {
    match expr {
        Expr::IntLit(_, _) | Expr::FloatLit(_, _, _) | Expr::BoolLit(_, _) | Expr::StrLit(_, _) | Expr::Var(_, _) => {}
        Expr::UnitWrap { expr, .. } | Expr::Cast { expr, .. } | Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. } | Expr::Old { expr, .. } | Expr::Try { expr, .. } => {
            collect_expr_calls(expr, out);
        }
        Expr::Binary { lhs, rhs, .. } => { collect_expr_calls(lhs, out); collect_expr_calls(rhs, out); }
        Expr::Call { callee, args, .. } => {
            out.insert(callee.as_str());
            args.iter().for_each(|a| collect_expr_calls(&a.expr, out));
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_calls(receiver, out);
            args.iter().for_each(|a| collect_expr_calls(&a.expr, out));
        }
    }
}

fn collect_stmt_calls<'a>(stmts: &'a [Stmt], out: &mut BTreeSet<&'a str>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { value, .. } => collect_expr_calls(value, out),
            Stmt::Assign { target, value, .. } => { collect_expr_calls(target, out); collect_expr_calls(value, out); }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_expr_calls(cond, out);
                collect_stmt_calls(then_body, out);
                collect_stmt_calls(else_body, out);
            }
            Stmt::While { cond, body, .. } => { collect_expr_calls(cond, out); collect_stmt_calls(body, out); }
            Stmt::Match { scrutinee, arms, .. } => {
                collect_expr_calls(scrutinee, out);
                arms.iter().for_each(|a| collect_stmt_calls(&a.body, out));
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => collect_expr_calls(e, out),
            Stmt::Return { value: None, .. } => {}
        }
    }
}

fn dfs_cycle<'a>(node: &'a str, graph: &BTreeMap<&'a str, BTreeSet<&'a str>>, state: &mut BTreeMap<&'a str, u8>) -> Result<(), EmitError> {
    state.insert(node, 1);
    if let Some(callees) = graph.get(node) {
        for &callee in callees.iter().filter(|c| graph.contains_key(**c)) {
            match state.get(callee).copied().unwrap_or(0) {
                1 => return Err(unsupported(TARGET, format!("recursive call `{node} -> {callee}`"))),
                0 => dfs_cycle(callee, graph, state)?,
                _ => {}
            }
        }
    }
    state.insert(node, 2);
    Ok(())
}

fn check_acyclic_calls(module: &Module) -> Result<(), EmitError> {
    let mut graph: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for item in &module.items {
        if let Item::Fn(f) = item {
            let mut callees = BTreeSet::new();
            collect_stmt_calls(&f.body, &mut callees);
            graph.insert(f.sig.name.as_str(), callees);
        }
    }
    let mut state: BTreeMap<&str, u8> = BTreeMap::new();
    for &name in graph.keys() {
        if state.get(name).copied().unwrap_or(0) == 0 { dfs_cycle(name, &graph, &mut state)?; }
    }
    Ok(())
}

fn emit_wgsl_cast(expr: &Expr, ty: &TypeExpr, ctx: &EmitContext, st: &WgslFnState<'_>, helpers: &mut BTreeSet<WgslHelper>) -> Result<String, EmitError> {
    let dst = wgsl_scalar_of(Some(ty), ctx).ok_or_else(|| unsupported(TARGET, format!("cast to `{ty}`")))?;
    if let Some(n) = const_int_literal(expr) {
        let ok = match dst {
            WgslScalar::I32 => (i128::from(i32::MIN)..=i128::from(i32::MAX)).contains(&n),
            WgslScalar::U32 => (0..=i128::from(u32::MAX)).contains(&n),
            WgslScalar::F32 => true,
        };
        if !ok { return Err(unsupported(TARGET, format!("cast literal `{n}` to `{ty}`"))); }
        return Ok(format!("{}({n})", wgsl_scalar_name(dst)));
    }
    if matches!(expr, Expr::Call { callee, .. } if callee == "arrayLength") {
        return Ok(format!("{}({})", wgsl_scalar_name(dst), emit_wgsl_expr(expr, None, ctx, st, helpers)?));
    }
    if matches!(expr, Expr::FloatLit(v, _, _) if v.is_finite())
        || matches!(expr, Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } if matches!(inner.as_ref(), Expr::FloatLit(v, _, _) if v.is_finite()))
    {
        let inner = emit_wgsl_expr(expr, None, ctx, st, helpers)?;
        return Ok(wgsl_cast_expr(WgslScalar::F32, dst, &inner, helpers));
    }
    let src_ty = ctx.infer_expr_type(expr, &st.locals).ok_or_else(|| unsupported(TARGET, format!("cast to `{ty}`")))?;
    let src = wgsl_scalar_of(Some(&src_ty), ctx).ok_or_else(|| unsupported(TARGET, format!("cast from `{src_ty}` to `{ty}`")))?;
    let inner = emit_wgsl_expr(expr, Some(&src_ty), ctx, st, helpers)?;
    Ok(wgsl_cast_expr(src, dst, &inner, helpers))
}

fn emit_wgsl_record_ctor(callee: &str, args: &[CallArg], ctx: &EmitContext, st: &WgslFnState<'_>, helpers: &mut BTreeSet<WgslHelper>) -> Result<String, EmitError> {
    let rec = ctx.records.get(callee).ok_or_else(|| unsupported(TARGET, format!("unknown record `{callee}`")))?;
    check_not_must(rec, TARGET)?;
    if args.len() != rec.fields.len() { return Err(unsupported(TARGET, format!("record `{callee}` field count mismatch"))); }
    let mut rendered = Vec::with_capacity(args.len());
    if args.iter().all(|a| a.name.is_some()) {
        let by_name: BTreeMap<&str, &Expr> = args.iter().filter_map(|a| a.name.as_deref().map(|n| (n, &a.expr))).collect();
        for f in &rec.fields {
            let expr = by_name.get(f.name.as_str()).ok_or_else(|| unsupported(TARGET, format!("missing field `{}` on `{callee}`", f.name)))?;
            rendered.push(emit_wgsl_expr(expr, Some(&f.ty), ctx, st, helpers)?);
        }
    } else if args.iter().all(|a| a.name.is_none()) {
        for (a, f) in args.iter().zip(&rec.fields) { rendered.push(emit_wgsl_expr(&a.expr, Some(&f.ty), ctx, st, helpers)?); }
    } else {
        return Err(unsupported(TARGET, format!("mixed record args on `{callee}`")));
    }
    Ok(format!("{callee}({})", rendered.join(", ")))
}

fn emit_wgsl_call(callee: &str, args: &[CallArg], ctx: &EmitContext, st: &WgslFnState<'_>, helpers: &mut BTreeSet<WgslHelper>) -> Result<String, EmitError> {
    check_call_aliasing(args, TARGET)?;
    if callee == "arrayLength" && args.len() == 1 {
        let arr_ty = ctx.infer_expr_type(&args[0].expr, &st.locals).ok_or_else(|| unsupported(TARGET, "arrayLength on unknown type"))?;
        return match ctx.resolve_base(&arr_ty) {
            TypeExpr::Array { size, .. } => Ok(size.to_string()),
            _ => Err(unsupported(TARGET, "arrayLength on non-Array")),
        };
    }
    if callee == "arrayGet" && args.len() == 2 {
        let arr_ty = ctx.infer_expr_type(&args[0].expr, &st.locals).ok_or_else(|| unsupported(TARGET, "arrayGet on unknown type"))?;
        if let TypeExpr::Array { size, .. } = ctx.resolve_base(&arr_ty) {
            let base = emit_wgsl_expr(&args[0].expr, None, ctx, st, helpers)?;
            if let Expr::IntLit(idx, _) = args[1].expr && (0..(*size as i128)).contains(&idx) {
                return Ok(format!("({base}[{idx}])"));
            }
            if let Some(idx_ty) = ctx.infer_expr_type(&args[1].expr, &st.locals)
                && matches!(ctx.resolve_base(&idx_ty), TypeExpr::Named(n) if n == "Int32" || n == "UInt32")
            {
                return Ok(format!("({base}[{}])", emit_wgsl_expr(&args[1].expr, Some(&idx_ty), ctx, st, helpers)?));
            }
        }
        return Err(unsupported(TARGET, "dynamic or out-of-bounds arrayGet"));
    }
    if ctx.records.contains_key(callee) { return emit_wgsl_record_ctor(callee, args, ctx, st, helpers); }
    let sig = ctx.functions.get(callee).ok_or_else(|| unsupported(TARGET, format!("call to `{callee}`")))?;
    let mut rendered = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let p_ty = sig.params.get(idx).map(|p| &p.ty);
        rendered.push(match (&a.mode, &a.expr) {
            (ParamMode::Edit, Expr::Var(n, _)) if st.ptr_params.contains(n.as_str()) => n.clone(),
            (ParamMode::Edit, Expr::Var(n, _)) => format!("&{n}"),
            (ParamMode::Edit, other) => format!("&({})", emit_wgsl_expr(other, p_ty, ctx, st, helpers)?),
            (_, other) => emit_wgsl_expr(other, p_ty, ctx, st, helpers)?,
        });
    }
    Ok(format!("{callee}({})", rendered.join(", ")))
}

fn emit_wgsl_expr(expr: &Expr, expected: Option<&TypeExpr>, ctx: &EmitContext, st: &WgslFnState<'_>, helpers: &mut BTreeSet<WgslHelper>) -> Result<String, EmitError> {
    match expr {
        Expr::IntLit(n, _) if (i128::from(i32::MIN)..=i128::from(u32::MAX)).contains(n) => Ok(n.to_string()),
        Expr::IntLit(n, _) => Err(unsupported(TARGET, format!("integer literal `{n}` out of 32-bit range"))),
        Expr::FloatLit(v, raw, _) if v.is_finite() => Ok(raw.clone()),
        Expr::FloatLit(_, _, _) => Err(unsupported(TARGET, "non-finite float literal")),
        Expr::BoolLit(b, _) => Ok(b.to_string()),
        Expr::StrLit(_, _) => Err(unsupported(TARGET, "String literal")),
        Expr::Var(v, _) => {
            if !st.locals.contains_key(v) && ctx.variants.contains_key(v) {
                return Err(unsupported(TARGET, format!("choice variant `{v}`")));
            }
            Ok(if st.ptr_params.contains(v.as_str()) { format!("(*{v})") } else { v.clone() })
        }
        Expr::UnitWrap { expr, unit, .. } => {
            let base = ctx.units.get(unit).ok_or_else(|| unsupported(TARGET, format!("unknown unit `{unit}`")))?;
            let _ = wgsl_type(base, ctx)?;
            emit_wgsl_expr(expr, Some(base), ctx, st, helpers)
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
        Expr::Cast { expr, ty, .. } => emit_wgsl_cast(expr, ty, ctx, st, helpers),
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => {
            if let Expr::IntLit(n, _) = expr.as_ref() {
                let neg = n.checked_neg().ok_or_else(|| unsupported(TARGET, "int literal overflow"))?;
                if (i128::from(i32::MIN)..=i128::from(i32::MAX)).contains(&neg) { return Ok(neg.to_string()); }
                return Err(unsupported(TARGET, format!("integer literal `{neg}` out of 32-bit range")));
            }
            if let Expr::FloatLit(v, raw, _) = expr.as_ref() {
                return if v.is_finite() { Ok(format!("-({raw})")) } else { Err(unsupported(TARGET, "non-finite float literal")) };
            }
            let scalar = wgsl_scalar_of(ctx.infer_expr_type(expr, &st.locals).as_ref(), ctx).or_else(|| wgsl_scalar_of(expected, ctx));
            let inner = emit_wgsl_expr(expr, expected, ctx, st, helpers)?;
            match scalar {
                Some(WgslScalar::I32) => { helpers.insert(WgslHelper::NegI32); Ok(format!("sal_neg_i32({inner})")) }
                Some(WgslScalar::U32) => Err(unsupported(TARGET, "unary negation on UInt32")),
                _ => Ok(format!("-({inner})")),
            }
        }
        Expr::Unary { op: UnaryOp::Not, expr, .. } => Ok(format!("!({})", emit_wgsl_expr(expr, Some(&TypeExpr::named("Bool")), ctx, st, helpers)?)),
        Expr::Binary { op, lhs, rhs, .. } => {
            let (l_inf, r_inf) = (ctx.infer_expr_type(lhs, &st.locals), ctx.infer_expr_type(rhs, &st.locals));
            let op_s_ty = wgsl_scalar_of(l_inf.as_ref(), ctx).or_else(|| wgsl_scalar_of(r_inf.as_ref(), ctx)).or_else(|| wgsl_scalar_of(expected, ctx));
            let is_arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
            let child_exp = if is_arith || matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                op_s_ty.map(wgsl_scalar_sal_type)
            } else {
                Some(TypeExpr::named("Bool"))
            };
            let l = emit_wgsl_expr(lhs, child_exp.as_ref(), ctx, st, helpers)?;
            let r = emit_wgsl_expr(rhs, child_exp.as_ref(), ctx, st, helpers)?;
            if is_arith {
                match op_s_ty {
                    Some(s) => if let Some(h) = wgsl_bin_helper(s, *op) {
                        helpers.insert(h);
                        return Ok(format!("{}({l}, {r})", wgsl_helper_name(h)));
                    },
                    None if matches!(l_inf, Some(TypeExpr::Named(ref n)) if n == "Float")
                        || matches!(r_inf, Some(TypeExpr::Named(ref n)) if n == "Float") => {}
                    None => return Err(unsupported(TARGET, format!("untyped integer `{op}`"))),
                }
            }
            let op_s = match op { BinOp::And => "&&", BinOp::Or => "||", _ => &op.to_string() };
            Ok(format!("({l} {op_s} {r})"))
        }
        Expr::FieldAccess { base, field, .. } => Ok(format!("{}.{field}", emit_wgsl_expr(base, None, ctx, st, helpers)?)),
        Expr::Call { callee, args, .. } => emit_wgsl_call(callee, args, ctx, st, helpers),
        Expr::MethodCall { method, .. } => Err(unsupported(TARGET, format!("method call `.{method}(...)`"))),
    }
}

fn emit_wgsl_stmt(out: &mut String, stmt: &Stmt, indent: usize, ctx: &EmitContext, st: &mut WgslFnState<'_>, helpers: &mut BTreeSet<WgslHelper>) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        Stmt::Let { mutable, name, ty, value, .. } => {
            if let Some(t) = ty { let _ = wgsl_type(t, ctx)?; }
            let rhs = emit_wgsl_expr(value, ty.as_ref(), ctx, st, helpers)?;
            let var_ty = match ty {
                Some(t) => t.clone(),
                None => ctx.infer_expr_type(value, &st.locals).ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?,
            };
            let kw = if *mutable { "var" } else { "let" };
            let _ = writeln!(out, "{pad}{kw} {name}: {} = {rhs};", wgsl_type(&var_ty, ctx)?);
            st.locals.insert(name.clone(), var_ty);
        }
        Stmt::Assign { target, value, .. } => {
            let t_ty = ctx.infer_expr_type(target, &st.locals);
            let _ = writeln!(out, "{pad}{} = {};", emit_wgsl_expr(target, None, ctx, st, helpers)?, emit_wgsl_expr(value, t_ty.as_ref(), ctx, st, helpers)?);
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let _ = writeln!(out, "{pad}if ({}) {{", emit_wgsl_expr(cond, Some(&TypeExpr::named("Bool")), ctx, st, helpers)?);
            let saved = st.locals.clone();
            for s in then_body { emit_wgsl_stmt(out, s, indent + 4, ctx, st, helpers)?; }
            st.locals = saved.clone();
            if !else_body.is_empty() {
                let _ = writeln!(out, "{pad}}} else {{");
                for s in else_body { emit_wgsl_stmt(out, s, indent + 4, ctx, st, helpers)?; }
                st.locals = saved;
            }
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::While { cond, body, .. } => {
            let _ = writeln!(out, "{pad}while ({}) {{", emit_wgsl_expr(cond, Some(&TypeExpr::named("Bool")), ctx, st, helpers)?);
            let saved = st.locals.clone();
            for s in body { emit_wgsl_stmt(out, s, indent + 4, ctx, st, helpers)?; }
            st.locals = saved;
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::Return { value: Some(e), .. } => { let _ = writeln!(out, "{pad}return {};", emit_wgsl_expr(e, Some(st.ret_ty), ctx, st, helpers)?); }
        Stmt::Return { value: None, .. } => { let _ = writeln!(out, "{pad}return;"); }
        Stmt::Expr { expr, .. } => { let _ = writeln!(out, "{pad}{};", emit_wgsl_expr(expr, None, ctx, st, helpers)?); }
        Stmt::Match { .. } => return Err(unsupported(TARGET, "match")),
    }
    Ok(())
}

fn emit_wgsl_fn(out: &mut String, f: &FnDecl, ctx: &EmitContext, helpers: &mut BTreeSet<WgslHelper>) -> Result<(), EmitError> {
    if !f.sig.effects.is_pure() {
        return Err(unsupported(TARGET, format!("effectful function `{}` (effects {})", f.sig.name, f.sig.effects)));
    }
    let ret = if ctx.resolve_base(&f.sig.ret) == &TypeExpr::named("Unit") { String::new() } else { format!(" -> {}", wgsl_type(&f.sig.ret, ctx)?) };
    let mut state = WgslFnState { ptr_params: BTreeSet::new(), locals: BTreeMap::new(), ret_ty: &f.sig.ret };
    let mut params = Vec::with_capacity(f.sig.params.len());
    for p in &f.sig.params {
        let pt = wgsl_type(&p.ty, ctx)?;
        state.locals.insert(p.name.clone(), p.ty.clone());
        if p.mode == ParamMode::Edit {
            state.ptr_params.insert(p.name.as_str());
            params.push(format!("{}: ptr<function, {pt}>", p.name));
        } else {
            params.push(format!("{}: {pt}", p.name));
        }
    }
    let _ = writeln!(out, "fn {}({}){ret} {{", f.sig.name, params.join(", "));
    for s in &f.body { emit_wgsl_stmt(out, s, 4, ctx, &mut state, helpers)?; }
    out.push_str("}\n\n");
    Ok(())
}

pub fn emit(module: &Module, ctx: &EmitContext) -> Result<String, EmitError> {
    check_acyclic_calls(module)?;
    let mut helpers = BTreeSet::new();
    let mut body = String::new();
    for item in &module.items {
        match item {
            Item::Unit(u) => {
                let b = wgsl_scalar_of(Some(&u.base), ctx)
                    .ok_or_else(|| unsupported(TARGET, format!("unit `{}` over `{}`", u.name, u.base)))?;
                let _ = writeln!(body, "alias {} = {};\n", u.name, wgsl_scalar_name(b));
            }
            Item::Record(r) => {
                check_not_must(r, TARGET)?;
                if r.fields.is_empty() { return Err(unsupported(TARGET, format!("empty record `{}`", r.name))); }
                let _ = writeln!(body, "struct {} {{", r.name);
                for f in &r.fields { let _ = writeln!(body, "    {}: {},", f.name, wgsl_type(&f.ty, ctx)?); }
                body.push_str("}\n\n");
            }
            Item::Choice(c) => return Err(unsupported(TARGET, format!("choice `{}`", c.name))),
            Item::Interface(i) => return Err(unsupported(TARGET, format!("interface `{}`", i.name))),
            Item::ExternFn(sig) => return Err(unsupported(TARGET, format!("extern function `{}`", sig.name))),
            Item::Fn(f) => emit_wgsl_fn(&mut body, f, ctx, &mut helpers)?,
        }
    }
    let mut out = String::from("// Generated by SAL Stage 0 — WebGPU Shading Language (WGSL) GPU compute subset\n\n");
    emit_wgsl_helpers(&mut out, &helpers);
    out.push_str(&body);
    Ok(out)
}
