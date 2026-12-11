use sal_core::ast::{CallArg, ContractClause, Expr, Stmt};

/// Lowered function contracts ready for runtime enforcement by target emitters.
///
/// `requires` clauses are checked at function entry in declaration order.
/// `old_bindings` capture entry snapshots referenced by rewritten `ensures`
/// clauses, where each `old(expr)` has been replaced with a fresh snapshot
/// variable and `result` has been rewritten to the emitter's return binding.
#[derive(Debug, Clone, Default)]
pub(crate) struct LoweredContracts {
    pub requires: Vec<Expr>,
    pub old_bindings: Vec<(String, Expr)>,
    pub ensures: Vec<Expr>,
}

/// Lower a function's `requires` and `ensures` clauses for code generation.
///
/// Every `Expr::Old { expr, .. }` inside an `ensures` clause is lifted into an
/// entry snapshot binding named `{old_prefix}{idx}` and replaced with a
/// variable reference. Every `Expr::Var("result", ..)` inside an `ensures`
/// clause is rewritten to `Expr::Var(result_name, ..)`.
#[must_use]
pub(crate) fn lower_fn_contracts(
    contracts: &[ContractClause],
    old_prefix: &str,
    result_name: &str,
) -> LoweredContracts {
    // @sace-calls rewrite_ensures_expr
    let mut lowered = LoweredContracts::default();
    for clause in contracts {
        match clause {
            ContractClause::Requires(expr, _) => lowered.requires.push(expr.clone()),
            ContractClause::Ensures(expr, _) => {
                let rewritten =
                    rewrite_ensures_expr(expr, old_prefix, result_name, &mut lowered.old_bindings);
                lowered.ensures.push(rewritten);
            }
        }
    }
    lowered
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

fn rewrite_call_args(
    args: &[CallArg],
    old_prefix: &str,
    result_name: &str,
    old_bindings: &mut Vec<(String, Expr)>,
) -> Vec<CallArg> {
    args.iter()
        .map(|arg| CallArg {
            mode: arg.mode,
            name: arg.name.clone(),
            expr: rewrite_ensures_expr(&arg.expr, old_prefix, result_name, old_bindings),
            span: arg.span,
        })
        .collect()
}

fn rewrite_ensures_expr(
    expr: &Expr,
    old_prefix: &str,
    result_name: &str,
    old_bindings: &mut Vec<(String, Expr)>,
) -> Expr {
    // @sace-calls rewrite_call_args
    match expr {
        Expr::IntLit(_, _)
        | Expr::FloatLit(_, _, _)
        | Expr::BoolLit(_, _)
        | Expr::StrLit(_, _) => expr.clone(),
        Expr::Var(name, span) if name == "result" => Expr::Var(result_name.to_string(), *span),
        Expr::Var(_, _) => expr.clone(),
        Expr::Old { expr: inner, span } => {
            let name = format!("{old_prefix}{}", old_bindings.len());
            old_bindings.push((name.clone(), (**inner).clone()));
            Expr::Var(name, *span)
        }
        Expr::UnitWrap { expr, unit, span } => Expr::UnitWrap {
            expr: Box::new(rewrite_ensures_expr(expr, old_prefix, result_name, old_bindings)),
            unit: unit.clone(),
            span: *span,
        },
        Expr::Cast { expr, ty, span } => Expr::Cast {
            expr: Box::new(rewrite_ensures_expr(expr, old_prefix, result_name, old_bindings)),
            ty: ty.clone(),
            span: *span,
        },
        Expr::Unary { op, expr, span } => Expr::Unary {
            op: *op,
            expr: Box::new(rewrite_ensures_expr(expr, old_prefix, result_name, old_bindings)),
            span: *span,
        },
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_ensures_expr(lhs, old_prefix, result_name, old_bindings)),
            rhs: Box::new(rewrite_ensures_expr(rhs, old_prefix, result_name, old_bindings)),
            span: *span,
        },
        Expr::FieldAccess { base, field, span } => Expr::FieldAccess {
            base: Box::new(rewrite_ensures_expr(base, old_prefix, result_name, old_bindings)),
            field: field.clone(),
            span: *span,
        },
        Expr::Call { callee, args, span } => Expr::Call {
            callee: callee.clone(),
            args: rewrite_call_args(args, old_prefix, result_name, old_bindings),
            span: *span,
        },
        Expr::MethodCall { receiver, method, args, span } => Expr::MethodCall {
            receiver: Box::new(rewrite_ensures_expr(receiver, old_prefix, result_name, old_bindings)),
            method: method.clone(),
            args: rewrite_call_args(args, old_prefix, result_name, old_bindings),
            span: *span,
        },
        Expr::Try { expr, span } => Expr::Try {
            expr: Box::new(rewrite_ensures_expr(expr, old_prefix, result_name, old_bindings)),
            span: *span,
        },
    }
}
