use sal_core::ast::{CallArg, ContractClause, Expr, FnDecl, ParamMode, Pattern, Stmt};
use std::collections::{BTreeMap, BTreeSet};

/// Lowered function contracts ready for runtime enforcement by target emitters.
///
/// `requires` clauses are checked at function entry in declaration order.
/// `old_bindings` capture entry snapshots referenced by rewritten `ensures`
/// clauses, where each `old(expr)` (and any non-`edit` parameter shadowed by a
/// body binding) has been replaced with a guaranteed-fresh snapshot variable
/// and `result` has been rewritten to the hygienic `result_name`.
#[derive(Debug, Clone, Default)]
pub(crate) struct LoweredContracts {
    pub requires: Vec<Expr>,
    pub old_bindings: Vec<(String, Expr)>,
    pub ensures: Vec<Expr>,
    pub result_name: String,
}

struct RewriteState<'a> {
    old_prefix: &'a str,
    result_name: String,
    old_counter: usize,
    occupied: BTreeSet<String>,
    shadowed_params: BTreeSet<String>,
    param_snapshots: BTreeMap<String, String>,
    old_bindings: Vec<(String, Expr)>,
}

fn fresh_name(occupied: &mut BTreeSet<String>, stem: &str) -> String {
    if occupied.insert(stem.to_string()) {
        return stem.to_string();
    }
    let mut idx = 1usize;
    loop {
        let cand = format!("{stem}_{idx}");
        if occupied.insert(cand.clone()) {
            return cand;
        }
        idx += 1;
    }
}

fn fresh_indexed_name(occupied: &mut BTreeSet<String>, prefix: &str, counter: &mut usize) -> String {
    loop {
        let cand = format!("{prefix}{}", *counter);
        *counter += 1;
        if occupied.insert(cand.clone()) {
            return cand;
        }
    }
}

fn collect_expr_names(expr: &Expr, names: &mut BTreeSet<String>) {
    match expr {
        Expr::IntLit(_, _)
        | Expr::FloatLit(_, _, _)
        | Expr::BoolLit(_, _)
        | Expr::StrLit(_, _) => {}
        Expr::Var(name, _) => {
            names.insert(name.clone());
        }
        Expr::Old { expr, .. }
        | Expr::UnitWrap { expr, .. }
        | Expr::Cast { expr, .. }
        | Expr::Unary { expr, .. }
        | Expr::Try { expr, .. }
        | Expr::FieldAccess { base: expr, .. } => collect_expr_names(expr, names),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_names(lhs, names);
            collect_expr_names(rhs, names);
        }
        Expr::Call { callee, args, .. } => {
            names.insert(callee.clone());
            for arg in args {
                collect_expr_names(&arg.expr, names);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_names(receiver, names);
            for arg in args {
                collect_expr_names(&arg.expr, names);
            }
        }
        // @sace-calls collect_body_names
        Expr::If { cond, then_body, else_body, .. } => {
            collect_expr_names(cond, names);
            collect_body_names(then_body, names, &mut BTreeSet::new());
            collect_body_names(else_body, names, &mut BTreeSet::new());
        }
        Expr::Match { scrutinee, arms, .. } => {
            collect_expr_names(scrutinee, names);
            arms.iter().for_each(|arm| collect_body_names(&arm.body, names, &mut BTreeSet::new()));
        }
        Expr::ArrayLit { elements, .. } => elements.iter().for_each(|e| collect_expr_names(e, names)),
    }
}

fn collect_body_names(
    stmts: &[Stmt],
    occupied: &mut BTreeSet<String>,
    body_bindings: &mut BTreeSet<String>,
) {
    // @sace-calls collect_expr_names
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                occupied.insert(name.clone());
                body_bindings.insert(name.clone());
                collect_expr_names(value, occupied);
            }
            Stmt::Assign { target, value, .. } => {
                collect_expr_names(target, occupied);
                collect_expr_names(value, occupied);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_expr_names(cond, occupied);
                collect_body_names(then_body, occupied, body_bindings);
                collect_body_names(else_body, occupied, body_bindings);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_names(cond, occupied);
                collect_body_names(body, occupied, body_bindings);
            }
            Stmt::ForRange { var, start, end, body, .. } => {
                occupied.insert(var.clone());
                body_bindings.insert(var.clone());
                collect_expr_names(start, occupied);
                collect_expr_names(end, occupied);
                collect_body_names(body, occupied, body_bindings);
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
            Stmt::Match { scrutinee, arms, .. } => {
                collect_expr_names(scrutinee, occupied);
                for arm in arms {
                    if let Pattern::Variant { bindings, .. } = &arm.pattern {
                        for b in bindings {
                            if b != "_" {
                                occupied.insert(b.clone());
                                body_bindings.insert(b.clone());
                            }
                        }
                    }
                    collect_body_names(&arm.body, occupied, body_bindings);
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(expr) = value {
                    collect_expr_names(expr, occupied);
                }
            }
            Stmt::Expr { expr, .. } => collect_expr_names(expr, occupied),
        }
    }
}

/// Lower a function's `requires` and `ensures` clauses for code generation with
/// hygienic snapshot and return-binding names.
///
/// Collects all identifiers in parameters, body bindings, and referenced
/// expressions so generated `result_name` and `old` snapshot variables never
/// collide with user names. Any non-`edit` parameter shadowed by a body binding
/// and referenced in `ensures` is snapshotted at function entry so body locals
/// cannot hijack postconditions.
#[must_use]
pub(crate) fn lower_fn_contracts(
    f: &FnDecl,
    old_prefix: &str,
    result_stem: &str,
) -> LoweredContracts {
    // @sace-calls collect_body_names collect_expr_names fresh_name rewrite_ensures_expr
    let mut occupied = BTreeSet::new();
    let mut body_bindings = BTreeSet::new();
    occupied.insert(f.sig.name.clone());
    for p in &f.sig.params {
        occupied.insert(p.name.clone());
    }
    collect_body_names(&f.body, &mut occupied, &mut body_bindings);
    for clause in &f.contracts {
        match clause {
            ContractClause::Requires(expr, _) | ContractClause::Ensures(expr, _) => {
                collect_expr_names(expr, &mut occupied);
            }
        }
    }

    let result_name = fresh_name(&mut occupied, result_stem);
    let shadowed_params = f
        .sig
        .params
        .iter()
        .filter(|p| p.mode != ParamMode::Edit && body_bindings.contains(&p.name))
        .map(|p| p.name.clone())
        .collect();

    let mut rw = RewriteState {
        old_prefix,
        result_name: result_name.clone(),
        old_counter: 0,
        occupied,
        shadowed_params,
        param_snapshots: BTreeMap::new(),
        old_bindings: Vec::new(),
    };
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    for clause in &f.contracts {
        match clause {
            ContractClause::Requires(expr, _) => requires.push(expr.clone()),
            ContractClause::Ensures(expr, _) => {
                ensures.push(rewrite_ensures_expr(expr, &mut rw));
            }
        }
    }
    LoweredContracts {
        requires,
        old_bindings: rw.old_bindings,
        ensures,
        result_name,
    }
}

/// Returns `true` if every execution path through `stmts` terminates via an
/// explicit `Stmt::Return`.
///
/// Emitters use this to decide whether a `Unit`-returning function needs a
/// trailing `ensures` check at the implicit end of its body without emitting
/// unreachable code.
#[must_use]
pub(crate) fn stmts_always_returns(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Return { .. } => true,
        Stmt::If { then_body, else_body, .. } => {
            !else_body.is_empty()
                && stmts_always_returns(then_body)
                && stmts_always_returns(else_body)
        }
        Stmt::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|arm| stmts_always_returns(&arm.body))
        }
        _ => false,
    })
}

fn rewrite_call_args(args: &[CallArg], rw: &mut RewriteState<'_>) -> Vec<CallArg> {
    args.iter()
        .map(|arg| CallArg {
            mode: arg.mode,
            name: arg.name.clone(),
            expr: rewrite_ensures_expr(&arg.expr, rw),
            span: arg.span,
        })
        .collect()
}

fn rewrite_ensures_expr(expr: &Expr, rw: &mut RewriteState<'_>) -> Expr {
    // @sace-calls fresh_indexed_name rewrite_call_args
    match expr {
        Expr::IntLit(_, _)
        | Expr::FloatLit(_, _, _)
        | Expr::BoolLit(_, _)
        | Expr::StrLit(_, _) => expr.clone(),
        Expr::Var(name, span) if name == "result" => Expr::Var(rw.result_name.clone(), *span),
        Expr::Var(name, span) if rw.shadowed_params.contains(name) => {
            let snap = if let Some(existing) = rw.param_snapshots.get(name) {
                existing.clone()
            } else {
                let fresh = fresh_indexed_name(&mut rw.occupied, rw.old_prefix, &mut rw.old_counter);
                rw.old_bindings.push((fresh.clone(), Expr::Var(name.clone(), *span)));
                rw.param_snapshots.insert(name.clone(), fresh.clone());
                fresh
            };
            Expr::Var(snap, *span)
        }
        Expr::Var(_, _) => expr.clone(),
        Expr::Old { expr: inner, span } => {
            let name = fresh_indexed_name(&mut rw.occupied, rw.old_prefix, &mut rw.old_counter);
            rw.old_bindings.push((name.clone(), (**inner).clone()));
            Expr::Var(name, *span)
        }
        Expr::UnitWrap { expr, unit, span } => Expr::UnitWrap {
            expr: Box::new(rewrite_ensures_expr(expr, rw)),
            unit: unit.clone(),
            span: *span,
        },
        Expr::Cast { expr, ty, span } => Expr::Cast {
            expr: Box::new(rewrite_ensures_expr(expr, rw)),
            ty: ty.clone(),
            span: *span,
        },
        Expr::Unary { op, expr, span } => Expr::Unary {
            op: *op,
            expr: Box::new(rewrite_ensures_expr(expr, rw)),
            span: *span,
        },
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_ensures_expr(lhs, rw)),
            rhs: Box::new(rewrite_ensures_expr(rhs, rw)),
            span: *span,
        },
        Expr::FieldAccess { base, field, span } => Expr::FieldAccess {
            base: Box::new(rewrite_ensures_expr(base, rw)),
            field: field.clone(),
            span: *span,
        },
        Expr::Call { callee, args, span, type_args } => Expr::Call {
            callee: callee.clone(),
            args: rewrite_call_args(args, rw),
            span: *span,
            type_args: type_args.clone(),
        },
        Expr::MethodCall { receiver, method, args, span } => Expr::MethodCall {
            receiver: Box::new(rewrite_ensures_expr(receiver, rw)),
            method: method.clone(),
            args: rewrite_call_args(args, rw),
            span: *span,
        },
        Expr::Try { expr, span } => Expr::Try {
            expr: Box::new(rewrite_ensures_expr(expr, rw)),
            span: *span,
        },
        // The emit pre-pass (`p111_contract`) hoists every clause holding a branch into a
        // helper call whose arguments carry `result` / `old(...)`, so none reaches here; one
        // that did would be rejected by the emitter as an unlowered branch expression.
        Expr::If { .. } | Expr::Match { .. } => expr.clone(),
        Expr::ArrayLit { elements, span } => Expr::ArrayLit {
            elements: elements.iter().map(|e| rewrite_ensures_expr(e, rw)).collect(),
            span: *span,
        },
    }
}
