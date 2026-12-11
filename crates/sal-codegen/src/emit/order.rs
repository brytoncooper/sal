use super::{EmitError, unsupported};
use sal_core::ast::{Expr, Item, Stmt, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn types_in_dependency_order<'a>(
    items: &[&'a Item],
    target: &'static str,
) -> Result<Vec<&'a Item>, EmitError> {
    // @sace-calls dependency_order
    // @sace-calls item_type_dependencies
    let declarations = items
        .iter()
        .copied()
        .filter(|item| matches!(item, Item::Unit(_) | Item::Record(_) | Item::Choice(_)))
        .map(|item| (item, item_type_dependencies(item)));
    dependency_order(declarations, target, "cyclic type")
}

pub(super) fn functions_in_dependency_order<'a>(
    items: &[&'a Item],
    target: &'static str,
) -> Result<Vec<&'a Item>, EmitError> {
    // @sace-calls collect_stmt_calls
    let declarations = items.iter().copied().filter_map(|item| {
        let Item::Fn(function) = item else {
            return None;
        };
        let mut callees = BTreeSet::new();
        collect_stmt_calls(&function.body, &mut callees);
        Some((item, callees))
    });
    dependency_order(declarations, target, "recursive call")
}

// Kahn's algorithm picks the lexically first declaration among all ready nodes.
fn dependency_order<'a>(
    declarations: impl Iterator<Item = (&'a Item, BTreeSet<&'a str>)>,
    target: &'static str,
    cycle: &'static str,
) -> Result<Vec<&'a Item>, EmitError> {
    let graph: BTreeMap<_, _> = declarations
        .map(|(item, dependencies)| (item.name(), (item, dependencies)))
        .collect();
    let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut pending = BTreeMap::new();
    let mut ready = BTreeSet::new();
    for (&name, (_, dependencies)) in &graph {
        let mut count = 0;
        for &dependency in dependencies.iter().filter(|dep| graph.contains_key(**dep)) {
            users.entry(dependency).or_default().push(name);
            count += 1;
        }
        pending.insert(name, count);
        if count == 0 {
            ready.insert(name);
        }
    }

    let mut ordered = Vec::with_capacity(graph.len());
    while let Some(name) = ready.pop_first() {
        ordered.push(graph[name].0);
        for user in users.remove(name).into_iter().flatten() {
            if let Some(count) = pending.get_mut(user) {
                *count -= 1;
                if *count == 0 {
                    ready.insert(user);
                }
            }
        }
    }
    if ordered.len() != graph.len() {
        return Err(unsupported(target, cycle));
    }
    Ok(ordered)
}

fn collect_type_deps<'a>(ty: &'a TypeExpr, out: &mut BTreeSet<&'a str>) {
    match ty {
        TypeExpr::Named(n) => {
            out.insert(n.as_str());
        }
        TypeExpr::Array { elem, .. } => collect_type_deps(elem, out),
        TypeExpr::Generic { args, .. } => args.iter().for_each(|a| collect_type_deps(a, out)),
    }
}

fn item_type_dependencies(item: &Item) -> BTreeSet<&str> {
    // @sace-calls collect_type_deps
    let mut deps = BTreeSet::new();
    match item {
        Item::Unit(u) => collect_type_deps(&u.base, &mut deps),
        Item::Record(r) => r
            .fields
            .iter()
            .for_each(|f| collect_type_deps(&f.ty, &mut deps)),
        Item::Choice(c) => {
            for v in &c.variants {
                v.fields
                    .iter()
                    .for_each(|f| collect_type_deps(&f.ty, &mut deps));
            }
        }
        Item::Fn(_) | Item::ExternFn(_) | Item::Interface(_) | Item::Test(_) => {}
    }
    deps
}

fn collect_expr_calls<'a>(expr: &'a Expr, out: &mut BTreeSet<&'a str>) {
    match expr {
        Expr::IntLit(_, _)
        | Expr::FloatLit(_, _, _)
        | Expr::BoolLit(_, _)
        | Expr::StrLit(_, _)
        | Expr::Var(_, _) => {}
        Expr::UnitWrap { expr, .. }
        | Expr::Cast { expr, .. }
        | Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. } => {
            collect_expr_calls(expr, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_calls(lhs, out);
            collect_expr_calls(rhs, out);
        }
        Expr::Call { callee, args, .. } => {
            out.insert(callee.as_str());
            args.iter().for_each(|a| collect_expr_calls(&a.expr, out));
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_calls(receiver, out);
            args.iter().for_each(|a| collect_expr_calls(&a.expr, out));
        }
        // @sace-calls collect_stmt_calls
        Expr::If { cond, then_body, else_body, .. } => {
            collect_expr_calls(cond, out);
            collect_stmt_calls(then_body, out);
            collect_stmt_calls(else_body, out);
        }
        Expr::Match { scrutinee, arms, .. } => {
            collect_expr_calls(scrutinee, out);
            arms.iter().for_each(|arm| collect_stmt_calls(&arm.body, out));
        }
        Expr::ArrayLit { elements, .. } => elements.iter().for_each(|e| collect_expr_calls(e, out)),
    }
}

fn collect_stmt_calls<'a>(stmts: &'a [Stmt], out: &mut BTreeSet<&'a str>) {
    // @sace-calls collect_expr_calls
    for stmt in stmts {
        match stmt {
            Stmt::Let { value, .. } => collect_expr_calls(value, out),
            Stmt::Assign { target, value, .. } => {
                collect_expr_calls(target, out);
                collect_expr_calls(value, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_expr_calls(cond, out);
                collect_stmt_calls(then_body, out);
                collect_stmt_calls(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_calls(cond, out);
                collect_stmt_calls(body, out);
            }
            Stmt::ForRange { start, end, body, .. } => {
                collect_expr_calls(start, out);
                collect_expr_calls(end, out);
                collect_stmt_calls(body, out);
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
            Stmt::Match {
                scrutinee, arms, ..
            } => {
                collect_expr_calls(scrutinee, out);
                arms.iter().for_each(|a| collect_stmt_calls(&a.body, out));
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => {
                collect_expr_calls(e, out)
            }
            Stmt::Return { value: None, .. } => {}
        }
    }
}
