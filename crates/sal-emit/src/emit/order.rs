use super::{EmitError, unsupported};
use sal_core::ast::{Item, TypeExpr};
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
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().for_each(|p| collect_type_deps(&p.ty, out));
            collect_type_deps(ret, out);
        }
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
        Item::Fn(_) | Item::ExternFn(_) | Item::Interface(_) | Item::Test(_) | Item::Law(_) => {}
    }
    deps
}
