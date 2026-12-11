//! Contract clauses holding an expression-valued `if` / `match` are hoisted into pure
//! `Bool` helper functions, so every emitter (which checks contracts as plain expressions)
//! enforces them unchanged:
//!
//! ```text
//! ensures if x > 0 then result > old(x) else result == 0 end
//! // becomes
//! ensures sal_ct0(x, result, old(x))
//! function sal_ct0(x: T, sal_ct_res: R, sal_ct_old0: T) returns Bool
//!   return if x > 0 then sal_ct_res > sal_ct_old0 else sal_ct_res == 0 end
//! end
//! ```
//!
//! `result` and every `old(e)` stay at the call site, where the regular contract lowering
//! snapshots and rebinds them; the helper body is lowered like any other function.

#![forbid(unsafe_code)]

use super::common::EmitContext;
use super::p111_walk::{Node, bound_names, contains_branch, walk_expr, walk_stmts};
use sal_core::ast::{
    CallArg, ContractClause, EffectSet, Expr, FnDecl, FnSig, Item, Param, ParamMode, Stmt, TypeExpr,
    Visibility,
};
use std::collections::{BTreeMap, BTreeSet};

/// Every item, variant, parameter and local name of `items`: helper names avoid them all.
pub(super) fn function_names(items: &[Item]) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for item in items {
        names.insert(item.name().to_string());
        match item {
            Item::Choice(choice) => names.extend(choice.variants.iter().map(|v| v.name.clone())),
            Item::Fn(function) => {
                names.extend(function.sig.params.iter().map(|p| p.name.clone()));
                walk_stmts(&function.body, &mut |node| {
                    if let Node::Expr(Expr::Var(name, _)) = node {
                        names.insert(name.clone());
                    }
                    names.extend(bound_names(node).into_iter().map(str::to_string));
                });
            }
            _ => {}
        }
    }
    names
}

fn fresh(taken: &mut BTreeSet<String>, stem: &str) -> String {
    (0usize..)
        .map(|n| format!("{stem}{n}"))
        .find(|name| taken.insert(name.clone()))
        .unwrap_or_else(|| stem.to_string())
}

fn visit_stmts_mut(stmts: &mut [Stmt], f: &mut dyn FnMut(&mut Expr) -> bool) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } | Stmt::Return { value: Some(value), .. } => {
                visit_mut(value, f);
            }
            Stmt::Assign { target, value, .. } => {
                visit_mut(target, f);
                visit_mut(value, f);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                visit_mut(cond, f);
                visit_stmts_mut(then_body, f);
                visit_stmts_mut(else_body, f);
            }
            Stmt::While { cond, body, .. } => {
                visit_mut(cond, f);
                visit_stmts_mut(body, f);
            }
            Stmt::ForRange { start, end, body, .. } => {
                visit_mut(start, f);
                visit_mut(end, f);
                visit_stmts_mut(body, f);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                visit_mut(scrutinee, f);
                arms.iter_mut().for_each(|arm| visit_stmts_mut(&mut arm.body, f));
            }
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

/// Pre-order mutable walk; `f` returns `true` once it has replaced a node (no descent).
fn visit_mut(expr: &mut Expr, f: &mut dyn FnMut(&mut Expr) -> bool) {
    if f(expr) {
        return;
    }
    match expr {
        Expr::Unary { expr, .. }
        | Expr::Cast { expr, .. }
        | Expr::UnitWrap { expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. }
        | Expr::FieldAccess { base: expr, .. } => visit_mut(expr, f),
        Expr::Binary { lhs, rhs, .. } => {
            visit_mut(lhs, f);
            visit_mut(rhs, f);
        }
        Expr::Call { args, .. } => args.iter_mut().for_each(|arg| visit_mut(&mut arg.expr, f)),
        Expr::MethodCall { receiver, args, .. } => {
            visit_mut(receiver, f);
            args.iter_mut().for_each(|arg| visit_mut(&mut arg.expr, f));
        }
        Expr::ArrayLit { elements, .. } => elements.iter_mut().for_each(|e| visit_mut(e, f)),
        Expr::If { cond, then_body, else_body, .. } => {
            visit_mut(cond, f);
            visit_stmts_mut(then_body, f);
            visit_stmts_mut(else_body, f);
        }
        Expr::Match { scrutinee, arms, .. } => {
            visit_mut(scrutinee, f);
            arms.iter_mut().for_each(|arm| visit_stmts_mut(&mut arm.body, f));
        }
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => {}
    }
}

/// The helper for one branchy clause and the call replacing it; `None` if an `old(...)`
/// snapshot has no inferable type (the clause is then left for the emitter to reject).
// @sace-calls visit_mut
// @sace-calls fresh
fn hoist_clause(expr: &Expr, f: &FnDecl, ctx: &EmitContext, name: String, ensures: bool) -> Option<(Expr, FnDecl)> {
    let locals: BTreeMap<String, TypeExpr> = f.sig.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
    let mut used = BTreeSet::new();
    walk_expr(expr, &mut |node| {
        if let Node::Expr(Expr::Var(v, _)) = node {
            used.insert(v.clone());
        }
        used.extend(bound_names(node).into_iter().map(str::to_string));
    });
    used.extend(locals.keys().cloned());
    let (mut body, mut extra, mut failed) = (expr.clone(), Vec::<(String, TypeExpr, Expr)>::new(), false);
    let mut result_param: Option<String> = None;
    visit_mut(&mut body, &mut |node| {
        let (arg, ty, span) = match node {
            Expr::Old { expr: inner, span } => match ctx.infer_expr_type(inner, &locals) {
                Some(ty) => (Expr::Old { expr: inner.clone(), span: *span }, ty, *span),
                None => {
                    failed = true;
                    return true;
                }
            },
            Expr::Var(v, span) if ensures && v == "result" => {
                if let Some(param) = &result_param {
                    *node = Expr::Var(param.clone(), *span);
                    return true;
                }
                (Expr::Var(v.clone(), *span), f.sig.ret.clone(), *span)
            }
            _ => return false,
        };
        let is_result = matches!(&arg, Expr::Var(..));
        let param = fresh(&mut used, if is_result { "sal_ct_res" } else { "sal_ct_old" });
        if is_result {
            result_param = Some(param.clone());
        }
        extra.push((param.clone(), ty, arg));
        *node = Expr::Var(param, span);
        true
    });
    if failed {
        return None;
    }
    let mut mentioned = BTreeSet::new();
    walk_expr(&body, &mut |node| {
        if let Node::Expr(Expr::Var(v, _)) = node {
            mentioned.insert(v.clone());
        }
    });
    let span = expr.span();
    let read = |name: &str, ty: &TypeExpr| Param { mode: ParamMode::Read, name: name.to_string(), ty: ty.clone(), span };
    let arg = |expr: Expr| CallArg { mode: ParamMode::Read, name: None, expr, span };
    let mut params = Vec::new();
    let mut args = Vec::new();
    for p in f.sig.params.iter().filter(|p| mentioned.contains(&p.name)) {
        params.push(read(&p.name, &p.ty));
        args.push(arg(Expr::Var(p.name.clone(), span)));
    }
    for (param, ty, value) in extra {
        params.push(read(&param, &ty));
        args.push(arg(value));
    }
    let sig = FnSig {
        name: name.clone(),
        type_params: Vec::new(),
        params,
        ret: TypeExpr::named("Bool"),
        effects: EffectSet::default(),
        namespace: Vec::new(),
        visibility: Visibility::default(),
        span,
    };
    let helper = FnDecl { sig, contracts: Vec::new(), body: vec![Stmt::Return { value: Some(body), span }] };
    Some((Expr::Call { callee: name, args, span, type_args: Vec::new() }, helper))
}

/// `f` with every contract clause holding a branch expression replaced by a helper call,
/// plus those helpers (named outside `taken`, which grows by each new name).
// @sace-calls hoist_clause
// @sace-calls fresh
pub(super) fn hoist_contract_branches(f: &FnDecl, ctx: &EmitContext, taken: &mut BTreeSet<String>) -> (FnDecl, Vec<FnDecl>) {
    let mut out = f.clone();
    let mut helpers = Vec::new();
    for clause in &mut out.contracts {
        let ensures = matches!(clause, ContractClause::Ensures(..));
        let (ContractClause::Requires(expr, _) | ContractClause::Ensures(expr, _)) = clause;
        if !contains_branch(expr) {
            continue;
        }
        let name = fresh(taken, "sal_ct");
        if let Some((call, helper)) = hoist_clause(expr, f, ctx, name, ensures) {
            *expr = call;
            helpers.push(helper);
        }
    }
    (out, helpers)
}

#[cfg(test)]
mod tests {
    use super::fresh;
    use std::collections::BTreeSet;

    #[test]
    fn fresh_helper_names_skip_taken_ones() {
        let mut taken: BTreeSet<String> = ["sal_ct0".to_string()].into_iter().collect();
        assert_eq!(fresh(&mut taken, "sal_ct"), "sal_ct1");
        assert_eq!(fresh(&mut taken, "sal_ct"), "sal_ct2");
    }
}
