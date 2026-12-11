//! AST walkers for the Phase 1.1.1 emitter pre-pass (`p111_branch`).

#![forbid(unsafe_code)]

use sal_core::ast::{BinOp, Expr, MatchArm, ParamMode, Pattern, Stmt, UnaryOp};
use std::collections::BTreeSet;

/// One node visited by [`walk_stmts`] / [`walk_expr`].
#[derive(Clone, Copy)]
pub(super) enum Node<'a> {
    Expr(&'a Expr),
    Stmt(&'a Stmt),
    Arm(&'a MatchArm),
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

/// True when `expr` contains an expression-valued `if` or `match` anywhere.
pub(super) fn contains_branch(expr: &Expr) -> bool {
    matches!(expr, Expr::If { .. } | Expr::Match { .. }) || sub_exprs(expr).into_iter().any(contains_branch)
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
        f(Node::Arm(arm));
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

/// Names a node binds (`let`, `for`, pattern bindings).
pub(super) fn bound_names(node: Node<'_>) -> Vec<&str> {
    match node {
        Node::Stmt(Stmt::Let { name, .. } | Stmt::ForRange { var: name, .. }) => vec![name.as_str()],
        Node::Arm(MatchArm { pattern: Pattern::Variant { bindings, .. }, .. }) => {
            bindings.iter().map(String::as_str).collect()
        }
        _ => Vec::new(),
    }
}

/// True when `name` is bound anywhere inside `stmts`.
pub(super) fn binds_name(stmts: &[Stmt], name: &str) -> bool {
    let mut found = false;
    walk_stmts(stmts, &mut |node| found |= bound_names(node).contains(&name));
    found
}

/// Whether any expression in `stmts` reads the variable `name`.
pub(super) fn mentions(stmts: &[Stmt], name: &str) -> bool {
    let mut found = false;
    walk_stmts(stmts, &mut |node| found |= matches!(node, Node::Expr(Expr::Var(v, _)) if v == name));
    found
}

/// Roots a branch expression may write: assignment targets, `edit` arguments and method
/// receivers (a method may take its receiver by `edit`).
pub(super) fn assigned_roots(expr: &Expr) -> BTreeSet<String> {
    let mut roots = BTreeSet::new();
    walk_expr(expr, &mut |node| {
        let args = match node {
            Node::Stmt(Stmt::Assign { target, .. }) => {
                roots.extend(target.root_var().map(str::to_string));
                return;
            }
            Node::Expr(Expr::MethodCall { receiver, args, .. }) => {
                roots.extend(receiver.root_var().map(str::to_string));
                args
            }
            Node::Expr(Expr::Call { args, .. }) => args,
            _ => return,
        };
        let edits = args.iter().filter(|arg| arg.mode == ParamMode::Edit);
        roots.extend(edits.filter_map(|arg| arg.expr.root_var().map(str::to_string)));
    });
    roots
}

/// True when `expr` has no type of its own: untyped numeric literals (and arithmetic on
/// them), a non-empty array literal of such values, a rotate of one, or a branch expression
/// whose value tails are all loose (a diverging tail carries no type either). Such an operand
/// takes its sibling's (or the expected) type instead of defaulting to `Int`.
pub(crate) fn is_loose(expr: &Expr) -> bool {
    let tail = |body: &[Stmt]| match body.last() {
        Some(Stmt::Expr { expr, .. }) => is_loose(expr),
        _ => true,
    };
    match expr {
        Expr::If { then_body, else_body, .. } => tail(then_body) && tail(else_body),
        Expr::Match { arms, .. } => arms.iter().all(|arm| tail(&arm.body)),
        Expr::ArrayLit { elements, .. } => !elements.is_empty() && elements.iter().all(is_loose),
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => is_loose(expr),
        Expr::Binary { op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem, lhs, rhs, .. } => {
            is_loose(lhs) && is_loose(rhs)
        }
        Expr::Call { callee, args, .. } if matches!(callee.as_str(), "rotateLeft" | "rotateRight") => {
            args.first().is_some_and(|value| is_loose(&value.expr))
        }
        _ => expr.is_untyped_numeric(),
    }
}

/// True when every path through `body` leaves it via `return` / `break` / `continue`.
pub(super) fn body_diverges(body: &[Stmt]) -> bool {
    match body.last() {
        Some(Stmt::Return { .. } | Stmt::Break(_) | Stmt::Continue(_)) => true,
        Some(Stmt::Expr { expr, .. }) => branch_diverges(expr),
        Some(Stmt::If { then_body, else_body, .. }) => {
            !else_body.is_empty() && body_diverges(then_body) && body_diverges(else_body)
        }
        Some(Stmt::Match { arms, .. }) => !arms.is_empty() && arms.iter().all(|arm| body_diverges(&arm.body)),
        _ => false,
    }
}

/// True for an `if` / `match` expression none of whose branches yields a value.
pub(super) fn branch_diverges(expr: &Expr) -> bool {
    match expr {
        Expr::If { then_body, else_body, .. } => body_diverges(then_body) && body_diverges(else_body),
        Expr::Match { arms, .. } => !arms.is_empty() && arms.iter().all(|arm| body_diverges(&arm.body)),
        _ => false,
    }
}

fn rename_expr(expr: &mut Expr, from: &str, to: &str) {
    match expr {
        Expr::Var(name, _) if *name == from => to.clone_into(name),
        Expr::Unary { expr, .. }
        | Expr::Cast { expr, .. }
        | Expr::UnitWrap { expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. }
        | Expr::FieldAccess { base: expr, .. } => rename_expr(expr, from, to),
        Expr::Binary { lhs, rhs, .. } => {
            rename_expr(lhs, from, to);
            rename_expr(rhs, from, to);
        }
        Expr::Call { args, .. } => args.iter_mut().for_each(|arg| rename_expr(&mut arg.expr, from, to)),
        Expr::MethodCall { receiver, args, .. } => {
            rename_expr(receiver, from, to);
            args.iter_mut().for_each(|arg| rename_expr(&mut arg.expr, from, to));
        }
        Expr::ArrayLit { elements, .. } => elements.iter_mut().for_each(|e| rename_expr(e, from, to)),
        Expr::If { cond, then_body, else_body, .. } => {
            rename_expr(cond, from, to);
            rename_vars(then_body, from, to);
            rename_vars(else_body, from, to);
        }
        Expr::Match { scrutinee, arms, .. } => {
            rename_expr(scrutinee, from, to);
            arms.iter_mut().for_each(|arm| rename_vars(&mut arm.body, from, to));
        }
        _ => {}
    }
}

/// Renames every read of `from` to `to`; callers ensure `stmts` never rebinds `from`.
pub(super) fn rename_vars(stmts: &mut [Stmt], from: &str, to: &str) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } | Stmt::Return { value: Some(value), .. } => {
                rename_expr(value, from, to);
            }
            Stmt::Assign { target, value, .. } => {
                rename_expr(target, from, to);
                rename_expr(value, from, to);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                rename_expr(cond, from, to);
                rename_vars(then_body, from, to);
                rename_vars(else_body, from, to);
            }
            Stmt::While { cond, body, .. } => {
                rename_expr(cond, from, to);
                rename_vars(body, from, to);
            }
            Stmt::ForRange { start, end, body, .. } => {
                rename_expr(start, from, to);
                rename_expr(end, from, to);
                rename_vars(body, from, to);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                rename_expr(scrutinee, from, to);
                arms.iter_mut().for_each(|arm| rename_vars(&mut arm.body, from, to));
            }
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}
