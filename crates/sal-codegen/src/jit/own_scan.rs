//! Whether a module uses `Own<T>`, which gates the ownership (clone / drop) discipline of the
//! Cranelift lowering. A structural walk of every declaration and body (the same shape as
//! `dec_scope::module_uses_decimal`): a type mentioning `Own` anywhere, or a call to `own`.

use sal_core::ast::{ContractClause, Expr, FnSig, Item, Module, Stmt, TypeExpr};

/// True when `ty` is or contains `Own<...>`.
fn type_mentions_own(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(name) => name == "Own",
        TypeExpr::Generic { name, args } => name == "Own" || args.iter().any(type_mentions_own),
        TypeExpr::Array { elem, .. } => type_mentions_own(elem),
    }
}

/// True when a parameter or the result of `sig` mentions `Own`.
// @sace-calls type_mentions_own
fn sig_mentions_own(sig: &FnSig) -> bool {
    sig.params.iter().any(|p| type_mentions_own(&p.ty)) || type_mentions_own(&sig.ret)
}

/// True when `expr` calls `own` or names an `Own` type (casts, explicit type arguments).
// @sace-calls stmts_mention_own
// @sace-calls type_mentions_own
fn expr_mentions_own(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => false,
        Expr::UnitWrap { expr, .. }
        | Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. } => expr_mentions_own(expr),
        Expr::Cast { expr, ty, .. } => type_mentions_own(ty) || expr_mentions_own(expr),
        Expr::Binary { lhs, rhs, .. } => expr_mentions_own(lhs) || expr_mentions_own(rhs),
        Expr::Call { callee, args, type_args, .. } => {
            callee == "own" || type_args.iter().any(type_mentions_own) || args.iter().any(|a| expr_mentions_own(&a.expr))
        }
        Expr::MethodCall { receiver, args, .. } => expr_mentions_own(receiver) || args.iter().any(|a| expr_mentions_own(&a.expr)),
        Expr::If { cond, then_body, else_body, .. } => {
            expr_mentions_own(cond) || stmts_mention_own(then_body) || stmts_mention_own(else_body)
        }
        Expr::Match { scrutinee, arms, .. } => expr_mentions_own(scrutinee) || arms.iter().any(|arm| stmts_mention_own(&arm.body)),
        Expr::ArrayLit { elements, .. } => elements.iter().any(expr_mentions_own),
    }
}

/// True when any statement of `stmts` (recursively) mentions `Own`.
// @sace-calls expr_mentions_own
// @sace-calls type_mentions_own
fn stmts_mention_own(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Let { ty, value, .. } => ty.as_ref().is_some_and(type_mentions_own) || expr_mentions_own(value),
        Stmt::Assign { target, value, .. } => expr_mentions_own(target) || expr_mentions_own(value),
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_mentions_own(cond) || stmts_mention_own(then_body) || stmts_mention_own(else_body)
        }
        Stmt::While { cond, body, .. } => expr_mentions_own(cond) || stmts_mention_own(body),
        Stmt::ForRange { start, end, body, .. } => expr_mentions_own(start) || expr_mentions_own(end) || stmts_mention_own(body),
        Stmt::Match { scrutinee, arms, .. } => expr_mentions_own(scrutinee) || arms.iter().any(|arm| stmts_mention_own(&arm.body)),
        Stmt::Return { value, .. } => value.as_ref().is_some_and(expr_mentions_own),
        Stmt::Expr { expr, .. } => expr_mentions_own(expr),
        Stmt::Break(_) | Stmt::Continue(_) => false,
    })
}

/// True when any declaration or body of `module` mentions `Own` (gates the ownership pass).
// @sace-calls expr_mentions_own
// @sace-calls sig_mentions_own
// @sace-calls stmts_mention_own
// @sace-calls type_mentions_own
pub(crate) fn module_uses_own(module: &Module) -> bool {
    module.items.iter().any(|item| match item {
        Item::Unit(unit) => type_mentions_own(&unit.base),
        Item::Record(rec) => rec.fields.iter().any(|f| type_mentions_own(&f.ty)),
        Item::Choice(choice) => choice.variants.iter().any(|v| v.fields.iter().any(|f| type_mentions_own(&f.ty))),
        Item::Interface(iface) => iface.methods.iter().any(sig_mentions_own),
        Item::Fn(f) => {
            sig_mentions_own(&f.sig)
                || stmts_mention_own(&f.body)
                || f.contracts.iter().any(|c| match c {
                    ContractClause::Requires(e, _) | ContractClause::Ensures(e, _) => expr_mentions_own(e),
                })
        }
        Item::ExternFn(sig) => sig_mentions_own(sig),
        Item::Test(test) => stmts_mention_own(&test.body),
    })
}
