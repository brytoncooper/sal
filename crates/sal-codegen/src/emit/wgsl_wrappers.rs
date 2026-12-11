use super::wgsl_edit::wgsl_ident;
use super::wgsl_rt::{WgslHelper, WgslScalar, wgsl_scalar_of_name};
use super::{TARGET, WgslFnState, WgslSetup, emit_wgsl_expr, wgsl_type};
use crate::emit::{EmitContext, EmitError, unsupported};
use sal_core::ast::{CallArg, ContractClause, Expr, Item, Stmt, TypeExpr};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum WrapperKey {
    Edit(String, Vec<(usize, String, String)>),
    Record(String, Vec<usize>),
}

/// Reserve user names across the entire module because a local may shadow a module function.
pub(super) struct Wrappers {
    occupied: BTreeSet<String>,
    names: BTreeMap<WrapperKey, String>,
    pending: Vec<String>,
}

impl Wrappers {
    // @sace-calls collect_local_names
    pub(super) fn for_module(items: &[&Item]) -> Self {
        let mut occupied: BTreeSet<String> =
            items.iter().map(|item| wgsl_ident(item.name())).collect();
        for item in items {
            if let Item::Fn(function) = item {
                occupied.extend(function.sig.params.iter().map(|param| wgsl_ident(&param.name)));
                collect_local_names(&function.body, &mut occupied);
            }
        }
        Self {
            occupied,
            names: BTreeMap::new(),
            pending: Vec::new(),
        }
    }

    pub(super) fn available_wrapper_name(&self, stem: &str) -> String {
        let mut name = stem.to_owned();
        let mut suffix = 0;
        while self.occupied.contains(&name) {
            suffix += 1;
            name = format!("{stem}_{suffix}");
        }
        name
    }

    // @sace-calls available_wrapper_name
    pub(super) fn register_wrapper(
        &mut self,
        key: WrapperKey,
        stem: &str,
        declaration: &str,
    ) -> String {
        if let Some(name) = self.names.get(&key) {
            return name.clone();
        }
        let name = self.available_wrapper_name(stem);
        self.pending.push(format!("fn {name}{declaration}"));
        self.occupied.insert(name.clone());
        self.names.insert(key, name.clone());
        name
    }

    pub(super) fn emit_pending_wrappers(&mut self, out: &mut String) {
        for declaration in self.pending.drain(..) {
            out.push_str(&declaration);
        }
    }
}

fn collect_local_names(body: &[Stmt], occupied: &mut BTreeSet<String>) {
    for stmt in body {
        match stmt {
            Stmt::Let { name, .. } => {
                occupied.insert(wgsl_ident(name));
            }
            Stmt::If { then_body, else_body, .. } => {
                collect_local_names(then_body, occupied);
                collect_local_names(else_body, occupied);
            }
            Stmt::While { body, .. } => collect_local_names(body, occupied),
            Stmt::Match { arms, .. } => {
                for arm in arms {
                    collect_local_names(&arm.body, occupied);
                }
            }
            _ => {}
        }
    }
}

// @sace-calls register_record_ctor
// @sace-calls sequence_wgsl_operands
// @sace-calls is_pure_wgsl_literal
pub(super) fn emit_record_ctor(
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
    helpers: &mut BTreeSet<WgslHelper>,
    setup: &mut WgslSetup,
) -> Result<String, EmitError> {
    let record = ctx
        .records
        .get(callee)
        .ok_or_else(|| unsupported(TARGET, format!("unknown record {callee}")))?;
    if args.len() != record.fields.len() {
        return Err(unsupported(TARGET, format!("record {callee} field count mismatch")));
    }

    let named = args.iter().any(|arg| arg.name.is_some());
    let mut order = Vec::with_capacity(args.len());
    let mut values = Vec::with_capacity(args.len());
    let mut ops = Vec::with_capacity(args.len());
    for (index, arg) in args.iter().enumerate() {
        let position = match arg.name.as_deref() {
            Some(name) => record
                .fields
                .iter()
                .position(|field| field.name == name)
                .ok_or_else(|| unsupported(TARGET, format!("unknown field {name} on {callee}")))?,
            None if !named => index,
            None => return Err(unsupported(TARGET, format!("mixed record args on {callee}"))),
        };
        order.push(position);
        let (c0, u0) = (setup.calls, setup.user_calls);
        values.push(emit_wgsl_expr(&arg.expr, Some(&record.fields[position].ty), ctx, st, helpers, setup)?);
        ops.push(super::wgsl_edit::WgslOperand {
            ty: Some(&record.fields[position].ty),
            pos: setup.statements.len(),
            had_call: setup.calls > c0,
            had_user_call: setup.user_calls > u0,
            is_literal: super::wgsl_edit::is_pure_wgsl_literal(&arg.expr),
            is_edit: false,
        });
    }
    super::wgsl_edit::sequence_wgsl_operands(setup, &mut values, &ops, ctx, st)?;
    let target = if order.iter().copied().eq(0..args.len()) {
        wgsl_ident(callee)
    } else {
        register_record_ctor(record, order, ctx, st)?
    };
    Ok(format!("{target}({})", values.join(", ")))
}

// @sace-calls available_wrapper_name
// @sace-calls register_wrapper
fn register_record_ctor(
    record: &sal_core::ast::RecordDecl,
    order: Vec<usize>,
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
) -> Result<String, EmitError> {
    // Arguments are evaluated left to right where the original expression occurs.
    // Parameters hold those values until the struct can be assembled in field order.
    let mut params = Vec::with_capacity(order.len());
    let mut fields = vec![String::new(); order.len()];
    let mut wrappers = st.wrappers.borrow_mut();
    for (index, &position) in order.iter().enumerate() {
        let name = wrappers.available_wrapper_name(&format!("sal_argument{index}"));
        let ty = wgsl_type(&record.fields[position].ty, ctx)?;
        params.push(format!("{name}: {ty}"));
        fields[position] = name;
    }
    if fields.iter().any(String::is_empty) {
        return Err(unsupported(TARGET, format!("duplicate field on {}", record.name)));
    }
    let callee = wgsl_ident(&record.name);
    let declaration = format!(
        "({}) -> {callee} {{\n    return {callee}({});\n}}\n\n",
        params.join(", "),
        fields.join(", "),
    );
    Ok(wrappers.register_wrapper(
        WrapperKey::Record(callee.clone(), order),
        &format!("sal_construct_{callee}"),
        &declaration,
    ))
}

#[derive(Default)]
pub(super) struct WgslContracts {
    ensures: Vec<Expr>,
    contract_locals: BTreeMap<String, TypeExpr>,
    next_res: usize,
    used_names: BTreeSet<String>,
}

impl WgslContracts {
    // @sace-calls available_wrapper_name
    fn fresh_name(&mut self, stem: &str, wrappers: &RefCell<Wrappers>) -> String {
        let wrappers = wrappers.borrow();
        let mut name = wrappers.available_wrapper_name(stem);
        let mut suffix = 0;
        while !self.used_names.insert(name.clone()) {
            suffix += 1;
            name = wrappers.available_wrapper_name(&format!("{stem}_{suffix}"));
        }
        name
    }

    // @sace-calls fresh_name
    fn fresh_res_name(&mut self, wrappers: &RefCell<Wrappers>) -> String {
        let stem = if self.next_res == 0 {
            "sal_res".to_owned()
        } else {
            format!("sal_res_{}", self.next_res)
        };
        self.next_res += 1;
        self.fresh_name(&stem, wrappers)
    }

    // @sace-calls emit_contract_fault_check
    // @sace-calls map_expr
    // @sace-calls fresh_name
    pub(super) fn emit_entry(
        out: &mut String,
        clauses: &[ContractClause],
        ctx: &EmitContext,
        st: &WgslFnState<'_>,
        helpers: &mut BTreeSet<WgslHelper>,
        setup: &mut WgslSetup,
    ) -> Result<Self, EmitError> {
        if clauses.is_empty() {
            return Ok(Self::default());
        }
        let bool_ty = TypeExpr::named("Bool");
        for clause in clauses {
            if let ContractClause::Requires(expr, _) = clause {
                let cond = emit_wgsl_expr(expr, Some(&bool_ty), ctx, st, helpers, setup)?;
                setup.flush_statements(out, "    ");
                emit_contract_fault_check(out, &cond, "    ", st.ret_ty, ctx)?;
            }
        }
        let mut contracts = Self { contract_locals: st.locals.clone(), ..Self::default() };
        let mut old_index = 0usize;
        for clause in clauses {
            if let ContractClause::Ensures(expr, _) = clause {
                let rewritten = map_expr(expr, &mut |node| {
                    let Expr::Old { expr: inner, span } = node else { return Ok(None); };
                    let snap = contracts.fresh_name(&format!("sal_old_{old_index}"), st.wrappers);
                    old_index += 1;
                    let inner_ty = ctx.infer_expr_type(inner, &st.locals);
                    let val = emit_wgsl_expr(inner, inner_ty.as_ref(), ctx, st, helpers, setup)?;
                    setup.flush_statements(out, "    ");
                    let _ = writeln!(out, "    let {snap} = {val};");
                    if let Some(ty) = inner_ty {
                        contracts.contract_locals.insert(snap.clone(), ty);
                    }
                    Ok(Some(Expr::Var(snap, *span)))
                })?;
                contracts.ensures.push(rewritten);
            }
        }
        Ok(contracts)
    }
}

fn wgsl_zero_value(ty: &TypeExpr, ctx: &EmitContext) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => match wgsl_scalar_of_name(n) {
            Some(WgslScalar::I32) => Ok("0i".to_owned()),
            Some(WgslScalar::U32) => Ok("0u".to_owned()),
            Some(WgslScalar::F32) => Ok("0.0".to_owned()),
            None if n == "Bool" => Ok("false".to_owned()),
            None => Ok(format!("{}()", wgsl_type(ty, ctx)?)),
        },
        _ => Ok(format!("{}()", wgsl_type(ty, ctx)?)),
    }
}

// @sace-calls wgsl_zero_value
fn emit_contract_fault_check(
    out: &mut String,
    cond: &str,
    pad: &str,
    ret_ty: &TypeExpr,
    ctx: &EmitContext,
) -> Result<(), EmitError> {
    let _ = writeln!(out, "{pad}if (!({cond})) {{");
    let _ = writeln!(out, "{pad}    sal_fault = 1u;");
    if ctx.resolve_base(ret_ty) == &TypeExpr::named("Unit") {
        let _ = writeln!(out, "{pad}    return;");
    } else {
        let zero = wgsl_zero_value(ret_ty, ctx)?;
        let _ = writeln!(out, "{pad}    return {zero};");
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

// @sace-calls emit_contract_fault_check
// @sace-calls map_expr
pub(super) fn emit_ensures_checks(
    out: &mut String,
    res_name: Option<&str>,
    pad: &str,
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
    helpers: &mut BTreeSet<WgslHelper>,
    setup: &mut WgslSetup,
) -> Result<(), EmitError> {
    if st.contracts.ensures.is_empty() {
        return Ok(());
    }
    let mut locals = st.contracts.contract_locals.clone();
    if let Some(name) = res_name {
        locals.insert(name.to_owned(), st.ret_ty.clone());
    }
    let check_st = WgslFnState {
        ptr_params: st.ptr_params.clone(),
        locals,
        ret_ty: st.ret_ty,
        wrappers: st.wrappers,
        contracts: WgslContracts::default(),
    };
    let bool_ty = TypeExpr::named("Bool");
    for clause in &st.contracts.ensures {
        let expr = match res_name {
            Some(name) => map_expr(clause, &mut |node| match node {
                Expr::Var(v, span) if v == "result" => Ok(Some(Expr::Var(name.to_owned(), *span))),
                _ => Ok(None),
            })?,
            None => clause.clone(),
        };
        let cond = emit_wgsl_expr(&expr, Some(&bool_ty), ctx, &check_st, helpers, setup)?;
        setup.flush_statements(out, pad);
        emit_contract_fault_check(out, &cond, pad, st.ret_ty, ctx)?;
    }
    Ok(())
}

// @sace-calls emit_ensures_checks
// @sace-calls fresh_res_name
pub(super) fn emit_wgsl_return(
    out: &mut String,
    value: Option<&Expr>,
    pad: &str,
    ctx: &EmitContext,
    st: &mut WgslFnState<'_>,
    helpers: &mut BTreeSet<WgslHelper>,
    setup: &mut WgslSetup,
) -> Result<(), EmitError> {
    let unit_fn = ctx.resolve_base(st.ret_ty) == &TypeExpr::named("Unit");
    let Some(expr) = value.filter(|v| !(unit_fn && matches!(v, Expr::Var(n, _) if n == "Unit"))) else {
        emit_ensures_checks(out, None, pad, ctx, st, helpers, setup)?;
        let _ = writeln!(out, "{pad}return;");
        return Ok(());
    };
    let val = emit_wgsl_expr(expr, Some(st.ret_ty), ctx, st, helpers, setup)?;
    setup.flush_statements(out, pad);
    if st.contracts.ensures.is_empty() {
        let _ = writeln!(out, "{pad}return {val};");
        return Ok(());
    }
    let res_name = st.contracts.fresh_res_name(st.wrappers);
    let ret_wgsl = wgsl_type(st.ret_ty, ctx)?;
    let _ = writeln!(out, "{pad}let {res_name}: {ret_wgsl} = {val};");
    emit_ensures_checks(out, Some(&res_name), pad, ctx, st, helpers, setup)?;
    let _ = writeln!(out, "{pad}return {res_name};");
    Ok(())
}

pub(super) fn body_always_returns(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Return { .. } => true,
        Stmt::If { then_body, else_body, .. } => {
            !else_body.is_empty() && body_always_returns(then_body) && body_always_returns(else_body)
        }
        _ => false,
    })
}

fn map_expr<F>(expr: &Expr, f: &mut F) -> Result<Expr, EmitError>
where
    F: FnMut(&Expr) -> Result<Option<Expr>, EmitError>,
{
    if let Some(replaced) = f(expr)? {
        return Ok(replaced);
    }
    let map_args = |args: &[CallArg], f: &mut F| -> Result<Vec<CallArg>, EmitError> {
        args.iter().map(|a| Ok(CallArg { expr: map_expr(&a.expr, f)?, ..a.clone() })).collect()
    };
    Ok(match expr {
        Expr::IntLit(_, _) | Expr::FloatLit(_, _, _) | Expr::BoolLit(_, _) | Expr::StrLit(_, _) | Expr::Var(_, _) => expr.clone(),
        Expr::UnitWrap { expr, unit, span } => Expr::UnitWrap { expr: Box::new(map_expr(expr, f)?), unit: unit.clone(), span: *span },
        Expr::Cast { expr, ty, span } => Expr::Cast { expr: Box::new(map_expr(expr, f)?), ty: ty.clone(), span: *span },
        Expr::Unary { op, expr, span } => Expr::Unary { op: *op, expr: Box::new(map_expr(expr, f)?), span: *span },
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary { op: *op, lhs: Box::new(map_expr(lhs, f)?), rhs: Box::new(map_expr(rhs, f)?), span: *span },
        Expr::FieldAccess { base, field, span } => Expr::FieldAccess { base: Box::new(map_expr(base, f)?), field: field.clone(), span: *span },
        Expr::Call { callee, args, span, type_args } => Expr::Call { callee: callee.clone(), args: map_args(args, f)?, span: *span, type_args: type_args.clone() },
        Expr::MethodCall { receiver, method, args, span } => Expr::MethodCall { receiver: Box::new(map_expr(receiver, f)?), method: method.clone(), args: map_args(args, f)?, span: *span },
        Expr::Old { expr, span } => Expr::Old { expr: Box::new(map_expr(expr, f)?), span: *span },
        Expr::Try { expr, span } => Expr::Try { expr: Box::new(map_expr(expr, f)?), span: *span },
        // Hoisted into `p111_contract` helper calls before emission (fail-closed if not).
        Expr::If { .. } | Expr::Match { .. } => expr.clone(),
        Expr::ArrayLit { elements, span } => Expr::ArrayLit { elements: elements.iter().map(|e| map_expr(e, f)).collect::<Result<_, _>>()?, span: *span },
    })
}
