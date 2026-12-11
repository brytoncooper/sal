//! AST walkers over function bodies and contracts (source-level checks before `SAL-MIR`).

#![forbid(unsafe_code)]

use sal_core::ast::{Expr, MatchArm, Stmt};

/// One node visited by [`walk_stmts`] / [`walk_expr`].
#[derive(Clone, Copy)]
pub(super) enum Node<'a> {
    Expr(&'a Expr),
    Stmt(&'a Stmt),
}

/// Direct child expressions of a non-branch expression.
fn sub_exprs(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::Unary { expr, .. }
        | Expr::Cast { expr, .. }
        | Expr::UnitWrap { expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. }
        | Expr::FieldAccess { base: expr, .. } => vec![expr],
        Expr::Binary { lhs, rhs, .. } => vec![lhs, rhs],
        Expr::Call { args, .. } => args.iter().map(|arg| &arg.expr).collect(),
        Expr::MethodCall { receiver, args, .. } => {
            std::iter::once(receiver.as_ref()).chain(args.iter().map(|arg| &arg.expr)).collect()
        }
        Expr::ArrayLit { elements, .. } => elements.iter().collect(),
        Expr::If { cond, .. } => vec![cond],
        Expr::Match { scrutinee, .. } => vec![scrutinee],
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => Vec::new(),
    }
}

pub(super) fn walk_expr(expr: &Expr, f: &mut dyn FnMut(Node<'_>)) {
    f(Node::Expr(expr));
    sub_exprs(expr).into_iter().for_each(|sub| walk_expr(sub, f));
    match expr {
        Expr::If { then_body, else_body, .. } => {
            walk_stmts(then_body, f);
            walk_stmts(else_body, f);
        }
        Expr::Match { arms, .. } => walk_arms(arms, f),
        _ => {}
    }
}

fn walk_arms(arms: &[MatchArm], f: &mut dyn FnMut(Node<'_>)) {
    for arm in arms {
        walk_stmts(&arm.body, f);
    }
}

pub(super) fn walk_stmts(stmts: &[Stmt], f: &mut dyn FnMut(Node<'_>)) {
    for stmt in stmts {
        f(Node::Stmt(stmt));
        match stmt {
            Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } | Stmt::Return { value: Some(value), .. } => {
                walk_expr(value, f);
            }
            Stmt::Assign { target, value, .. } => {
                walk_expr(target, f);
                walk_expr(value, f);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                walk_expr(cond, f);
                walk_stmts(then_body, f);
                walk_stmts(else_body, f);
            }
            Stmt::While { cond, body, .. } => {
                walk_expr(cond, f);
                walk_stmts(body, f);
            }
            Stmt::ForRange { start, end, body, .. } => {
                walk_expr(start, f);
                walk_expr(end, f);
                walk_stmts(body, f);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                walk_expr(scrutinee, f);
                walk_arms(arms, f);
            }
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}
