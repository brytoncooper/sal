//! Reachable call-graph analysis for entrypoint-scoped Cranelift JIT compilation.

use super::JitError;
use sal_core::ast::{ContractClause, Expr, FnDecl, Stmt};
use std::collections::{BTreeMap, BTreeSet};

fn collect_expr_callees<'a>(expr: &'a Expr, out: &mut BTreeSet<&'a str>) {
    match expr {
        Expr::IntLit(..)
        | Expr::FloatLit(..)
        | Expr::BoolLit(..)
        | Expr::StrLit(..)
        | Expr::Var(..) => {}
        Expr::UnitWrap { expr, .. }
        | Expr::Cast { expr, .. }
        | Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. } => collect_expr_callees(expr, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_callees(lhs, out);
            collect_expr_callees(rhs, out);
        }
        Expr::Call { callee, args, .. } => {
            out.insert(callee.as_str());
            for arg in args {
                collect_expr_callees(&arg.expr, out);
            }
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            out.insert(method.as_str());
            collect_expr_callees(receiver, out);
            for arg in args {
                collect_expr_callees(&arg.expr, out);
            }
        }
        // @sace-calls collect_stmts_callees
        Expr::If { cond, then_body, else_body, .. } => {
            collect_expr_callees(cond, out);
            collect_stmts_callees(then_body, out);
            collect_stmts_callees(else_body, out);
        }
        Expr::Match { scrutinee, arms, .. } => {
            collect_expr_callees(scrutinee, out);
            arms.iter().for_each(|arm| collect_stmts_callees(&arm.body, out));
        }
        Expr::ArrayLit { elements, .. } => elements.iter().for_each(|e| collect_expr_callees(e, out)),
    }
}

fn collect_stmts_callees<'a>(stmts: &'a [Stmt], out: &mut BTreeSet<&'a str>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { value, .. } => collect_expr_callees(value, out),
            Stmt::Assign { target, value, .. } => {
                collect_expr_callees(target, out);
                collect_expr_callees(value, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_expr_callees(cond, out);
                collect_stmts_callees(then_body, out);
                collect_stmts_callees(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_callees(cond, out);
                collect_stmts_callees(body, out);
            }
            Stmt::ForRange { start, end, body, .. } => {
                collect_expr_callees(start, out);
                collect_expr_callees(end, out);
                collect_stmts_callees(body, out);
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
            Stmt::Match {
                scrutinee, arms, ..
            } => {
                collect_expr_callees(scrutinee, out);
                for arm in arms {
                    collect_stmts_callees(&arm.body, out);
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(expr) = value {
                    collect_expr_callees(expr, out);
                }
            }
            Stmt::Expr { expr, .. } => collect_expr_callees(expr, out),
        }
    }
}

/// Compute the transitive set of reachable module functions and direct callees
/// starting from `entries` across `requires`/`ensures` contracts and function bodies.
pub fn reachable_call_targets<'a>(
    fns: &[&'a FnDecl],
    entries: &[&str],
) -> Result<(BTreeSet<&'a str>, BTreeSet<&'a str>), JitError> {
    let fn_map: BTreeMap<&'a str, &'a FnDecl> =
        fns.iter().map(|f| (f.sig.name.as_str(), *f)).collect();
    let mut visited_fns: BTreeSet<&'a str> = BTreeSet::new();
    let mut all_callees: BTreeSet<&'a str> = BTreeSet::new();
    let mut stack: Vec<&'a str> = Vec::with_capacity(entries.len());

    for &entry in entries {
        let Some((&key, _)) = fn_map.get_key_value(entry) else {
            return Err(JitError::FunctionNotFound(entry.to_string()));
        };
        if visited_fns.insert(key) {
            stack.push(key);
        }
    }

    while let Some(name) = stack.pop() {
        let Some(&decl) = fn_map.get(name) else {
            continue;
        };
        let mut direct = BTreeSet::new();
        for clause in &decl.contracts {
            match clause {
                ContractClause::Requires(expr, _) | ContractClause::Ensures(expr, _) => {
                    collect_expr_callees(expr, &mut direct);
                }
            }
        }
        collect_stmts_callees(&decl.body, &mut direct);
        for callee in direct {
            all_callees.insert(callee);
            if let Some((&key, _)) = fn_map.get_key_value(callee)
                && visited_fns.insert(key)
            {
                stack.push(key);
            }
        }
    }

    Ok((visited_fns, all_callees))
}
