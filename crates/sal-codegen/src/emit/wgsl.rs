#[path = "wgsl_edit.rs"]
mod wgsl_edit;

#[path = "wgsl_rt.rs"]
mod wgsl_rt;

#[path = "wgsl_wrappers.rs"]
mod wgsl_wrappers;

#[path = "wgsl_p111.rs"]
mod wgsl_p111;

use super::common::const_int_literal;
use super::order::{functions_in_dependency_order, types_in_dependency_order};
use super::{EmitContext, EmitError, check_call_aliasing, unsupported};
use sal_core::ast::{BinOp, CallArg, Expr, FnDecl, Item, ParamMode, Stmt, TypeExpr, UnaryOp};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use wgsl_edit::{WgslOperand, edit_place, edit_wrapper, is_pure_wgsl_literal, sequence_wgsl_operands, wgsl_ident};
use wgsl_rt::{
    WgslHelper, WgslScalar, emit_wgsl_helpers, wgsl_bin_helper, wgsl_cast_expr, wgsl_helper_name,
    wgsl_scalar_name, wgsl_scalar_of, wgsl_scalar_of_name, wgsl_scalar_sal_type,
};
use wgsl_wrappers::{WgslContracts, Wrappers, body_always_returns, emit_ensures_checks, emit_record_ctor, emit_wgsl_return};

const TARGET: &str = "wgsl";

struct WgslFnState<'a> {
    ptr_params: BTreeSet<&'a str>,
    locals: BTreeMap<String, TypeExpr>,
    ret_ty: &'a TypeExpr,
    wrappers: &'a RefCell<Wrappers>,
    contracts: WgslContracts,
}

#[derive(Default)]
struct WgslSetup {
    statements: String,
    calls: usize,
    user_calls: usize,
    next_temp: usize,
}

impl WgslSetup {
    fn temp(&mut self, st: &WgslFnState<'_>) -> String {
        let stem = format!("sal_temp{}", self.next_temp);
        self.next_temp += 1;
        st.wrappers.borrow().available_wrapper_name(&stem)
    }

    fn call(&mut self, value: String) -> String {
        self.calls += 1;
        value
    }

    // Preserve the earlier operand's value before emitting a later operand's setup.
    fn capture_operand(
        &mut self,
        value: &mut String,
        ty: Option<&TypeExpr>,
        position: usize,
        ctx: &EmitContext,
        st: &WgslFnState<'_>,
    ) -> Result<(), EmitError> {
        let temp = self.temp(st);
        let annotation = ty.map(|ty| wgsl_type(ty, ctx)).transpose()?
            .map_or_else(String::new, |ty| format!(": {ty}"));
        self.statements.insert_str(position, &format!("let {temp}{annotation} = {value};\n"));
        *value = temp;
        Ok(())
    }

    fn flush_statements(&mut self, out: &mut String, pad: &str) {
        for line in self.statements.lines() {
            let _ = writeln!(out, "{pad}{line}");
        }
        self.statements.clear();
    }
}

/// A rejected type's source spelling (monomorphization canonicalizes `Int64` / `Float64` and
/// lowers `Option` / `Result` to synthesized choices).
fn described(n: &str) -> String {
    match n {
        "Int" | "Float" => format!("`{n}` (64-bit `{n}64`)"),
        _ if n.starts_with("__sal_opt_") => format!("`{n}` (a monomorphized `Option`)"),
        _ if n.starts_with("__sal_res_") => format!("`{n}` (a monomorphized `Result`)"),
        _ => format!("`{n}`"),
    }
}

// @sace-calls described
fn wgsl_type(ty: &TypeExpr, ctx: &EmitContext) -> Result<String, EmitError> {
    if let TypeExpr::Named(n) = ty && ctx.units.contains_key(n) {
        return match ctx.resolve_base(ty) {
            TypeExpr::Named(base) if wgsl_scalar_of_name(base).is_some() => Ok(wgsl_ident(n)),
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
                    Some(_) => Ok(wgsl_ident(other)),
                    None if ctx.choices.contains_key(other) => Err(unsupported(TARGET, format!("choice {}", described(other)))),
                    None => Err(unsupported(TARGET, format!("type {}", described(other)))),
                },
            }
        }
        TypeExpr::Array { elem, size } if *size > 0 => Ok(format!("array<{}, {size}>", wgsl_type(elem, ctx)?)),
        TypeExpr::Array { .. } => Err(unsupported(TARGET, "zero-length Array")),
        TypeExpr::Generic { name, .. } => Err(unsupported(TARGET, format!("generic type `{name}`"))),
    }
}

fn emit_wgsl_cast(expr: &Expr, ty: &TypeExpr, ctx: &EmitContext, st: &WgslFnState<'_>, helpers: &mut BTreeSet<WgslHelper>, setup: &mut WgslSetup) -> Result<String, EmitError> {
    let dst = wgsl_scalar_of(Some(ty), ctx).ok_or_else(|| unsupported(TARGET, format!("cast to `{ty}`")))?;
    if let Some(n) = const_int_literal(expr) {
        let ok = match dst {
            WgslScalar::I32 => (i128::from(i32::MIN)..=i128::from(i32::MAX)).contains(&n),
            WgslScalar::U32 => (0..=i128::from(u32::MAX)).contains(&n),
            WgslScalar::F32 => true,
        };
        if !ok { return Err(unsupported(TARGET, format!("cast literal `{n}` to `{ty}`"))); }
        let suffix = if dst == WgslScalar::U32 { "u" } else { "" };
        return Ok(format!("{}({n}{suffix})", wgsl_scalar_name(dst)));
    }
    if matches!(expr, Expr::Call { callee, .. } if callee == "arrayLength") {
        return Ok(format!("{}({})", wgsl_scalar_name(dst), emit_wgsl_expr(expr, None, ctx, st, helpers, setup)?));
    }
    if matches!(expr, Expr::FloatLit(v, _, _) if v.is_finite())
        || matches!(expr, Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } if matches!(inner.as_ref(), Expr::FloatLit(v, _, _) if v.is_finite()))
    {
        let inner = emit_wgsl_expr(expr, None, ctx, st, helpers, setup)?;
        return Ok(wgsl_cast_expr(WgslScalar::F32, dst, &inner, helpers, setup));
    }
    let src_ty = ctx.infer_expr_type(expr, &st.locals).ok_or_else(|| unsupported(TARGET, format!("cast to `{ty}`")))?;
    let src = wgsl_scalar_of(Some(&src_ty), ctx).ok_or_else(|| unsupported(TARGET, format!("cast from `{src_ty}` to `{ty}`")))?;
    let inner = emit_wgsl_expr(expr, Some(&src_ty), ctx, st, helpers, setup)?;
    Ok(wgsl_cast_expr(src, dst, &inner, helpers, setup))
}

// @sace-calls edit_place
// @sace-calls edit_wrapper
// @sace-calls emit_record_ctor
// @sace-calls capture_operand
// @sace-calls sequence_wgsl_operands
// @sace-calls is_pure_wgsl_literal
// @sace-calls emit_wgsl_p111_call
fn emit_wgsl_call(callee: &str, args: &[CallArg], expected: Option<&TypeExpr>, ctx: &EmitContext, st: &WgslFnState<'_>, helpers: &mut BTreeSet<WgslHelper>, setup: &mut WgslSetup) -> Result<String, EmitError> {
    check_call_aliasing(args, TARGET)?;
    if let Some(res) = wgsl_p111::emit_wgsl_p111_call(callee, args, expected, ctx, st, helpers, setup) {
        return res;
    }
    if ctx.records.contains_key(callee) { return emit_record_ctor(callee, args, ctx, st, helpers, setup); }
    let sig = ctx.functions.get(callee).ok_or_else(|| unsupported(TARGET, format!("call to `{callee}`")))?;
    let mut rendered = Vec::with_capacity(args.len());
    let mut fields: Vec<(usize, &str, String)> = Vec::new();
    let mut ops = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let p_ty = sig.params.get(idx).map(|p| &p.ty);
        if a.mode == ParamMode::Edit {
            let (root, path) = edit_place(&a.expr)?;
            // Disjoint fields of one root share a single pointer (see `edit_wrapper`).
            let shared = !path.is_empty() && fields.iter().any(|field| field.1 == root);
            if !path.is_empty() { fields.push((idx, root, path)); }
            if shared { continue; }
            rendered.push(if st.ptr_params.contains(root) { wgsl_ident(root) } else { format!("&{}", wgsl_ident(root)) });
            ops.push(WgslOperand { ty: p_ty, pos: setup.statements.len(), had_call: false, had_user_call: false, is_literal: false, is_edit: true });
        } else {
            let (c0, u0) = (setup.calls, setup.user_calls);
            rendered.push(emit_wgsl_expr(&a.expr, p_ty, ctx, st, helpers, setup)?);
            ops.push(WgslOperand { ty: p_ty, pos: setup.statements.len(), had_call: setup.calls > c0, had_user_call: setup.user_calls > u0, is_literal: is_pure_wgsl_literal(&a.expr), is_edit: false });
        }
    }
    sequence_wgsl_operands(setup, &mut rendered, &ops, ctx, st)?;
    let target = if fields.is_empty() { wgsl_ident(callee) } else { edit_wrapper(sig, &fields, ctx, st)? };
    setup.user_calls += 1;
    Ok(setup.call(format!("{target}({})", rendered.join(", "))))
}

// @sace-calls sequence_wgsl_operands
// @sace-calls is_pure_wgsl_literal
// @sace-calls emit_wgsl_array_lit
// @sace-calls emit_wgsl_bit_not
// @sace-calls emit_wgsl_bitwise
fn emit_wgsl_expr(expr: &Expr, expected: Option<&TypeExpr>, ctx: &EmitContext, st: &WgslFnState<'_>, helpers: &mut BTreeSet<WgslHelper>, setup: &mut WgslSetup) -> Result<String, EmitError> {
    match expr {
        Expr::IntLit(n, _) => match wgsl_scalar_of(expected, ctx) {
            Some(WgslScalar::U32) if (0..=i128::from(u32::MAX)).contains(n) => Ok(format!("{n}u")),
            Some(WgslScalar::I32) if (i128::from(i32::MIN)..=i128::from(i32::MAX)).contains(n) => Ok(n.to_string()),
            None if (i128::from(i32::MIN)..=i128::from(i32::MAX)).contains(n) => Ok(n.to_string()),
            None if (0..=i128::from(u32::MAX)).contains(n) => Ok(format!("{n}u")),
            _ => Err(unsupported(TARGET, format!("integer literal `{n}` out of 32-bit range"))),
        },
        Expr::FloatLit(v, raw, _) if v.is_finite() => Ok(raw.clone()),
        Expr::FloatLit(_, _, _) => Err(unsupported(TARGET, "non-finite float literal")),
        Expr::BoolLit(b, _) => Ok(b.to_string()),
        Expr::StrLit(_, _) => Err(unsupported(TARGET, "String literal")),
        Expr::Var(v, _) => {
            if !st.locals.contains_key(v) && ctx.variants.contains_key(v) {
                return Err(unsupported(TARGET, format!("choice variant `{v}`")));
            }
            Ok(if st.ptr_params.contains(v.as_str()) { format!("(*{})", wgsl_ident(v)) } else { wgsl_ident(v) })
        }
        Expr::UnitWrap { expr, unit, .. } => {
            let base = ctx.units.get(unit).ok_or_else(|| unsupported(TARGET, format!("unknown unit `{unit}`")))?;
            let _ = wgsl_type(base, ctx)?;
            emit_wgsl_expr(expr, Some(base), ctx, st, helpers, setup)
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
        Expr::If { .. } | Expr::Match { .. } => Err(unsupported(TARGET, "if/match expressions")),
        Expr::ArrayLit { .. } => wgsl_p111::emit_wgsl_array_lit(expr, expected, ctx, st, helpers, setup),
        Expr::Cast { expr, ty, .. } => emit_wgsl_cast(expr, ty, ctx, st, helpers, setup),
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
            let inner = emit_wgsl_expr(expr, expected, ctx, st, helpers, setup)?;
            match scalar {
                Some(WgslScalar::I32) => { helpers.insert(WgslHelper::NegI32); Ok(setup.call(format!("sal_neg_i32({inner})"))) }
                Some(WgslScalar::U32) => Err(unsupported(TARGET, "unary negation on UInt32")),
                _ => Ok(format!("-({inner})")),
            }
        }
        Expr::Unary { op: UnaryOp::BitNot, expr: inner, .. } => wgsl_p111::emit_wgsl_bit_not(inner, expected, ctx, st, helpers, setup),
        Expr::Unary { op: UnaryOp::Not, expr, .. } => Ok(format!("!({})", emit_wgsl_expr(expr, Some(&TypeExpr::named("Bool")), ctx, st, helpers, setup)?)),
        Expr::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
            let ty = TypeExpr::named("Bool");
            let left = emit_wgsl_expr(lhs, Some(&ty), ctx, st, helpers, setup)?;
            let (rhs_start, calls_before_rhs) = (setup.statements.len(), setup.calls);
            let right = emit_wgsl_expr(rhs, Some(&ty), ctx, st, helpers, setup)?;
            if setup.calls == calls_before_rhs && setup.statements.len() == rhs_start {
                let operator = if *op == BinOp::And { "&&" } else { "||" };
                return Ok(format!("({left} {operator} {right})"));
            }
            // Naga can emit calls before a logical operator. Keep RHS calls inside an explicit branch.
            let rhs_setup = setup.statements.split_off(rhs_start);
            let result = setup.temp(st);
            let guard = if *op == BinOp::And { result.clone() } else { format!("!{result}") };
            let _ = writeln!(setup.statements, "var {result}: bool = {left};\nif ({guard}) {{");
            for line in rhs_setup.lines() { let _ = writeln!(setup.statements, "    {line}"); }
            let _ = writeln!(setup.statements, "    {result} = {right};\n}}");
            Ok(result)
        }
        Expr::Binary { op, lhs, rhs, .. } if op.is_bitwise() => wgsl_p111::emit_wgsl_bitwise((*op, lhs, rhs), expected, ctx, st, helpers, setup),
        Expr::Binary { op, lhs, rhs, .. } => {
            let (l_inf, r_inf) = (ctx.infer_expr_type(lhs, &st.locals), ctx.infer_expr_type(rhs, &st.locals));
            let op_s_ty = wgsl_scalar_of(l_inf.as_ref(), ctx).or_else(|| wgsl_scalar_of(r_inf.as_ref(), ctx)).or_else(|| wgsl_scalar_of(expected, ctx));
            let is_arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
            let child_exp = if is_arith || matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                op_s_ty.map(wgsl_scalar_sal_type)
            } else {
                Some(TypeExpr::named("Bool"))
            };
            let (c0, u0) = (setup.calls, setup.user_calls);
            let l = emit_wgsl_expr(lhs, child_exp.as_ref(), ctx, st, helpers, setup)?;
            let op0 = WgslOperand { ty: child_exp.as_ref().or(l_inf.as_ref()), pos: setup.statements.len(), had_call: setup.calls > c0, had_user_call: setup.user_calls > u0, is_literal: is_pure_wgsl_literal(lhs), is_edit: false };
            let (c1, u1) = (setup.calls, setup.user_calls);
            let r = emit_wgsl_expr(rhs, child_exp.as_ref(), ctx, st, helpers, setup)?;
            let op1 = WgslOperand { ty: child_exp.as_ref().or(r_inf.as_ref()), pos: setup.statements.len(), had_call: setup.calls > c1, had_user_call: setup.user_calls > u1, is_literal: is_pure_wgsl_literal(rhs), is_edit: false };
            let mut pair = [l, r];
            sequence_wgsl_operands(setup, &mut pair, &[op0, op1], ctx, st)?;
            let [l, r] = pair;
            if is_arith {
                match op_s_ty {
                    Some(s) => if let Some(h) = wgsl_bin_helper(s, *op) {
                        helpers.insert(h);
                        return Ok(setup.call(format!("{}({l}, {r})", wgsl_helper_name(h))));
                    },
                    None if matches!(l_inf, Some(TypeExpr::Named(ref n)) if n == "Float")
                        || matches!(r_inf, Some(TypeExpr::Named(ref n)) if n == "Float") => {
                        if *op == BinOp::Div {
                            helpers.insert(WgslHelper::DivF32);
                            return Ok(setup.call(format!("{}({l}, {r})", wgsl_helper_name(WgslHelper::DivF32))));
                        }
                    }
                    None => return Err(unsupported(TARGET, format!("untyped integer `{op}`"))),
                }
            }
            Ok(format!("({l} {op} {r})"))
        }
        Expr::FieldAccess { base, field, .. } => Ok(format!("{}.{}", emit_wgsl_expr(base, None, ctx, st, helpers, setup)?, wgsl_ident(field))),
        Expr::Call { callee, args, .. } => emit_wgsl_call(callee, args, expected, ctx, st, helpers, setup),
        Expr::MethodCall { method, .. } => Err(unsupported(TARGET, format!("method call `.{method}(...)`"))),
    }
}

// @sace-calls flush_statements
// @sace-calls emit_wgsl_return
fn emit_wgsl_stmt(out: &mut String, stmt: &Stmt, indent: usize, ctx: &EmitContext, st: &mut WgslFnState<'_>, helpers: &mut BTreeSet<WgslHelper>, setup: &mut WgslSetup) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        Stmt::Let { mutable, name, ty, value, .. } => {
            if let Some(t) = ty { let _ = wgsl_type(t, ctx)?; }
            let rhs = emit_wgsl_expr(value, ty.as_ref(), ctx, st, helpers, setup)?;
            let var_ty = match ty {
                Some(t) => t.clone(),
                None => ctx.infer_expr_type(value, &st.locals).ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?,
            };
            let kw = if *mutable { "var" } else { "let" };
            setup.flush_statements(out, &pad);
            let _ = writeln!(out, "{pad}{kw} {}: {} = {rhs};", wgsl_ident(name), wgsl_type(&var_ty, ctx)?);
            st.locals.insert(name.clone(), var_ty);
        }
        Stmt::Assign { target, value, .. } => {
            let t_ty = ctx.infer_expr_type(target, &st.locals);
            let target = emit_wgsl_expr(target, None, ctx, st, helpers, setup)?;
            let value = emit_wgsl_expr(value, t_ty.as_ref(), ctx, st, helpers, setup)?;
            setup.flush_statements(out, &pad);
            let _ = writeln!(out, "{pad}{target} = {value};");
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let cond = emit_wgsl_expr(cond, Some(&TypeExpr::named("Bool")), ctx, st, helpers, setup)?;
            setup.flush_statements(out, &pad);
            let _ = writeln!(out, "{pad}if ({cond}) {{");
            let saved = st.locals.clone();
            for s in then_body { emit_wgsl_stmt(out, s, indent + 4, ctx, st, helpers, setup)?; }
            st.locals = saved.clone();
            if !else_body.is_empty() {
                let _ = writeln!(out, "{pad}}} else {{");
                for s in else_body { emit_wgsl_stmt(out, s, indent + 4, ctx, st, helpers, setup)?; }
                st.locals = saved;
            }
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::ForRange { .. } => return Err(unsupported(TARGET, "`for` loop not lowered to `while`")),
        Stmt::Break(_) => { let _ = writeln!(out, "{pad}break;"); }
        Stmt::Continue(_) => { let _ = writeln!(out, "{pad}continue;"); }
        Stmt::While { cond, body, .. } => {
            let cond = emit_wgsl_expr(cond, Some(&TypeExpr::named("Bool")), ctx, st, helpers, setup)?;
            if setup.statements.is_empty() {
                let _ = writeln!(out, "{pad}while ({cond}) {{");
            } else {
                let _ = writeln!(out, "{pad}loop {{");
                setup.flush_statements(out, &format!("{pad}    "));
                let _ = writeln!(out, "{pad}    if (!({cond})) {{ break; }}");
            }
            let saved = st.locals.clone();
            for s in body { emit_wgsl_stmt(out, s, indent + 4, ctx, st, helpers, setup)?; }
            st.locals = saved;
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::Return { value, .. } => {
            emit_wgsl_return(out, value.as_ref(), &pad, ctx, st, helpers, setup)?;
        }
        Stmt::Expr { expr, .. } => {
            let value = emit_wgsl_expr(expr, None, ctx, st, helpers, setup)?;
            setup.flush_statements(out, &pad);
            if matches!(expr, Expr::Call { .. }) {
                let _ = writeln!(out, "{pad}{value};");
            } else {
                let _ = writeln!(out, "{pad}_ = {value};");
            }
        }
        Stmt::Match { .. } => return Err(unsupported(TARGET, "match")),
    }
    Ok(())
}

// @sace-calls emit_pending_wrappers
// @sace-calls emit_entry
// @sace-calls body_always_returns
// @sace-calls emit_ensures_checks
fn emit_wgsl_fn(out: &mut String, f: &FnDecl, ctx: &EmitContext, helpers: &mut BTreeSet<WgslHelper>, wrappers: &RefCell<Wrappers>) -> Result<(), EmitError> {
    if !f.sig.effects.is_pure() {
        return Err(unsupported(TARGET, format!("effectful function `{}` (effects {})", f.sig.name, f.sig.effects)));
    }
    let ret = if ctx.resolve_base(&f.sig.ret) == &TypeExpr::named("Unit") { String::new() } else { format!(" -> {}", wgsl_type(&f.sig.ret, ctx)?) };
    let mut state = WgslFnState { ptr_params: BTreeSet::new(), locals: BTreeMap::new(), ret_ty: &f.sig.ret, wrappers, contracts: WgslContracts::default() };
    let mut params = Vec::with_capacity(f.sig.params.len());
    for p in &f.sig.params {
        let pt = wgsl_type(&p.ty, ctx)?;
        state.locals.insert(p.name.clone(), p.ty.clone());
        if p.mode == ParamMode::Edit {
            state.ptr_params.insert(p.name.as_str());
            params.push(format!("{}: ptr<function, {pt}>", wgsl_ident(&p.name)));
        } else {
            params.push(format!("{}: {pt}", wgsl_ident(&p.name)));
        }
    }
    let mut code = format!("fn {}({}){ret} {{\n", wgsl_ident(&f.sig.name), params.join(", "));
    let mut setup = WgslSetup::default();
    state.contracts = WgslContracts::emit_entry(&mut code, &f.contracts, ctx, &state, helpers, &mut setup)?;
    for s in &f.body { emit_wgsl_stmt(&mut code, s, 4, ctx, &mut state, helpers, &mut setup)?; }
    if ret.is_empty() && !body_always_returns(&f.body) {
        emit_ensures_checks(&mut code, None, "    ", ctx, &state, helpers, &mut setup)?;
    }
    code.push_str("}\n\n");
    wrappers.borrow_mut().emit_pending_wrappers(out);
    out.push_str(&code);
    Ok(())
}

// @sace-calls for_module
// @sace-calls described
pub fn emit(items: &[&Item], ctx: &EmitContext) -> Result<String, EmitError> {
    // @sace-calls functions_in_dependency_order
    let functions = functions_in_dependency_order(items, TARGET)?;
    for &item in items {
        match item {
            Item::Choice(c) => return Err(unsupported(TARGET, format!("choice {}", described(&c.name)))),
            Item::Interface(i) => return Err(unsupported(TARGET, format!("interface `{}`", i.name))),
            Item::ExternFn(sig) => return Err(unsupported(TARGET, format!("extern function `{}`", sig.name))),
            _ => {}
        }
    }
    let mut helpers = BTreeSet::new();
    let mut body = String::new();
    let wrappers = RefCell::new(Wrappers::for_module(items));
    // @sace-calls types_in_dependency_order
    for item in types_in_dependency_order(items, TARGET)? {
        match item {
            Item::Unit(u) => {
                let b = wgsl_scalar_of(Some(&u.base), ctx)
                    .ok_or_else(|| unsupported(TARGET, format!("unit `{}` over `{}`", u.name, u.base)))?;
                let _ = writeln!(body, "alias {} = {};\n", wgsl_ident(&u.name), wgsl_scalar_name(b));
            }
            Item::Record(r) => {
                if r.fields.is_empty() { return Err(unsupported(TARGET, format!("empty record `{}`", r.name))); }
                let _ = writeln!(body, "struct {} {{", wgsl_ident(&r.name));
                for f in &r.fields { let _ = writeln!(body, "    {}: {},", wgsl_ident(&f.name), wgsl_type(&f.ty, ctx)?); }
                body.push_str("}\n\n");
            }
            _ => {}
        }
    }
    let mut needs_fault = false;
    for item in functions {
        if let Item::Fn(f) = item {
            needs_fault |= !f.contracts.is_empty();
            emit_wgsl_fn(&mut body, f, ctx, &mut helpers, &wrappers)?;
        }
    }
    let mut out = String::from("// Generated by SAL Stage 0 — WebGPU Shading Language (WGSL) GPU compute subset\n\n");
    emit_wgsl_helpers(&mut out, &helpers, needs_fault);
    out.push_str(&body);
    Ok(out)
}
