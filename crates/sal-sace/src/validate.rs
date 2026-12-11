//! Scoped O(|to_check| + deg) semantic validation, symbol analysis, and parsing for SAL.

use crate::LANGUAGE;
use sace_engine::{ParsedSymbol, SyntaxError};
use sace_model::{
    Contract, DependencyEdge, Diagnostic, EdgeKind, Snapshot, SymbolId, SymbolVersion,
};
use sal_core::checker::SymbolTable;
use crate::refs::{returns_fn_value, symbol_refs, symbol_refs_with};
use sal_core::{
    Item, SymbolRefKind, Visibility, check_symbol_against, extract_contract, parse_item, qualify,
};
use std::collections::{BTreeMap, BTreeSet};

/// Qualified names a reference written inside `namespace` may denote: the same
/// namespace first, then the top level. Qualified references denote themselves.
pub(crate) fn ref_candidates(namespace: &[String], name: &str) -> Vec<String> {
    if namespace.is_empty() || name.contains("::") {
        vec![name.to_string()]
    } else {
        vec![qualify(namespace, name), name.to_string()]
    }
}

/// Qualified variant names of a choice symbol, which `ns::Red` / `case Red` references
/// resolve to; empty for every other symbol (only choices are parsed).
pub(crate) fn choice_variant_names(sv: &SymbolVersion) -> Vec<String> {
    if sv.kind != "choice" {
        return Vec::new();
    }
    match parse_item(&sv.body) {
        Ok(Item::Choice(choice)) => choice.variants.iter().map(|v| qualify(&choice.namespace, &v.name)).collect(),
        _ => Vec::new(),
    }
}

/// SACE visibility label of a SAL item.
pub(crate) fn visibility_label(item: &Item) -> &'static str {
    match item.visibility() {
        Visibility::Public => "pub",
        Visibility::Private => "private",
    }
}

/// Resolve extracted AST symbol references (closure bodies included) into SACE dependency edges.
/// `returns_fn(id)` tells whether symbol `id` is a function declared to return `Fn` /
/// `FnOnce`, so a local initialised by calling it shadows same-named callees.
// @sace-calls ref_candidates
// @sace-calls symbol_refs_with
pub fn resolve_ref_edges(
    item: &Item,
    name_to_id: &BTreeMap<String, SymbolId>,
    returns_fn: &dyn Fn(&SymbolId) -> bool,
) -> BTreeSet<DependencyEdge> {
    let callee_returns_fn = |name: &str| {
        ref_candidates(item.namespace_path(), name)
            .iter()
            .find_map(|candidate| name_to_id.get(candidate))
            .is_some_and(returns_fn)
    };
    let mut refs = BTreeSet::new();
    for r in symbol_refs_with(item, &callee_returns_fn) {
        let target = ref_candidates(item.namespace_path(), &r.name)
            .iter()
            .find_map(|candidate| name_to_id.get(candidate));
        let edge = match target {
            Some(target_id) => DependencyEdge {
                to: target_id.clone(),
                kind: match r.kind {
                    SymbolRefKind::Calls => EdgeKind::Calls,
                    SymbolRefKind::TypeRef => EdgeKind::TypeRef,
                },
            },
            None => DependencyEdge {
                to: r.name,
                kind: EdgeKind::Unresolved,
            },
        };
        refs.insert(edge);
    }
    refs
}

// @sace-calls symbol_refs
fn collect_symbol_deps(
    sv: &SymbolVersion,
    item: &Item,
    ids: &mut BTreeSet<SymbolId>,
    names: &mut BTreeSet<String>,
) {
    names.insert(sv.display_name.clone());
    for edge in &sv.refs {
        if edge.kind != EdgeKind::Unresolved {
            ids.insert(edge.to.clone());
        } else {
            names.insert(edge.to.clone());
        }
    }
    for r in symbol_refs(item) {
        names.extend(ref_candidates(item.namespace_path(), &r.name));
    }
}

fn expand_context_items(
    overlay_snapshot: &Snapshot,
    target_items: &BTreeMap<SymbolId, Item>,
    mut frontier_ids: BTreeSet<SymbolId>,
    mut frontier_names: BTreeSet<String>,
) -> BTreeMap<SymbolId, Item> {
    let mut context_items = target_items.clone();
    let mut visited_ids: BTreeSet<SymbolId> = context_items.keys().cloned().collect();
    let mut visited_names: BTreeSet<String> = BTreeSet::new();

    while !frontier_ids.is_empty() || !frontier_names.is_empty() {
        let mut next_ids = BTreeSet::new();
        let mut next_names = BTreeSet::new();

        for dep_id in frontier_ids {
            if !visited_ids.insert(dep_id.clone()) {
                continue;
            }
            if let Some(sv) = overlay_snapshot.symbols.get(&dep_id)
                && sv.alive
                && sv.language == LANGUAGE
                && let Ok(item) = parse_item(&sv.body)
            {
                collect_symbol_deps(sv, &item, &mut next_ids, &mut next_names);
                context_items.insert(dep_id, item);
            }
        }

        let unseen_names: BTreeSet<String> = frontier_names
            .into_iter()
            .filter(|name| visited_names.insert(name.clone()))
            .collect();

        if !unseen_names.is_empty() {
            // @sace-calls choice_variant_names
            for (id, sv) in overlay_snapshot.live_symbols() {
                let named = unseen_names.contains(&sv.display_name)
                    || choice_variant_names(sv).iter().any(|v| unseen_names.contains(v));
                if sv.language != LANGUAGE || !named {
                    continue;
                }
                if !visited_ids.insert(id.clone()) {
                    continue;
                }
                if let Ok(item) = parse_item(&sv.body) {
                    collect_symbol_deps(sv, &item, &mut next_ids, &mut next_names);
                    context_items.insert(id.clone(), item);
                }
            }
        }

        frontier_ids = next_ids;
        frontier_names = next_names;
    }
    context_items
}

pub fn check_scoped_snapshot(
    overlay_snapshot: &Snapshot,
    to_check: &BTreeSet<SymbolId>,
) -> Result<(), Vec<Diagnostic>> {
    let mut target_items: BTreeMap<SymbolId, Item> = BTreeMap::new();
    let mut needed_ids: BTreeSet<SymbolId> = BTreeSet::new();
    let mut needed_names: BTreeSet<String> = BTreeSet::new();
    let mut diags: Vec<Diagnostic> = Vec::new();

    for sym_id in to_check {
        let Some(sv) = overlay_snapshot.symbols.get(sym_id) else {
            continue;
        };
        if !sv.alive || sv.language != LANGUAGE {
            continue;
        }
        match parse_item(&sv.body) {
            Ok(item) => {
                collect_symbol_deps(sv, &item, &mut needed_ids, &mut needed_names);
                target_items.insert(sym_id.clone(), item);
            }
            Err(e) => {
                diags.push(Diagnostic {
                    symbol_id: sym_id.clone(),
                    line: e.line,
                    message: e.message,
                    suggestion: None,
                });
            }
        }
    }

    if !diags.is_empty() {
        return Err(diags);
    }

    let context_items =
        expand_context_items(overlay_snapshot, &target_items, needed_ids, needed_names);

    let table = match SymbolTable::from_items(context_items.values()) {
        Ok(t) => t,
        Err(err) => {
            return Err(err
                .diagnostics
                .into_iter()
                .map(|d| Diagnostic {
                    symbol_id: d.symbol,
                    line: d.line,
                    message: d.message,
                    suggestion: d.suggestion,
                })
                .collect());
        }
    };

    for (sym_id, item) in &target_items {
        if let Err(err) = check_symbol_against(item, &table) {
            for d in err.diagnostics {
                diags.push(Diagnostic {
                    symbol_id: sym_id.clone(),
                    line: d.line,
                    message: d.message,
                    suggestion: d.suggestion,
                });
            }
        }
    }

    if diags.is_empty() {
        Ok(())
    } else {
        Err(diags)
    }
}

pub fn inspect_symbol_edges(
    overlay_snapshot: &Snapshot,
    symbol: &SymbolVersion,
) -> Result<(BTreeSet<DependencyEdge>, Contract), String> {
    let item = parse_item(&symbol.body).map_err(|e| e.to_string())?;
    let sc = extract_contract(&item);
    let contract = Contract::new(LANGUAGE, sc.surface);

    let mut name_to_id: BTreeMap<String, SymbolId> = BTreeMap::new();
    let mut variant_owners: Vec<(String, SymbolId)> = Vec::new();
    // @sace-calls choice_variant_names
    for (id, sv) in overlay_snapshot.live_symbols() {
        if sv.language == LANGUAGE {
            name_to_id.insert(sv.display_name.clone(), id.clone());
            variant_owners.extend(choice_variant_names(sv).into_iter().map(|v| (v, id.clone())));
        }
    }
    name_to_id.insert(item.qualified_name(), symbol.symbol_id.clone());
    // A variant reference depends on its choice; real symbol names take precedence.
    for (variant, owner) in variant_owners {
        name_to_id.entry(variant).or_insert(owner);
    }

    // @sace-calls returns_fn_value
    let returns_fn = |id: &SymbolId| {
        if *id == symbol.symbol_id {
            return returns_fn_value(&item);
        }
        overlay_snapshot
            .symbols
            .get(id)
            .filter(|sv| sv.alive && sv.language == LANGUAGE)
            .and_then(|sv| parse_item(&sv.body).ok())
            .is_some_and(|callee| returns_fn_value(&callee))
    };
    let refs = resolve_ref_edges(&item, &name_to_id, &returns_fn);
    Ok((refs, contract))
}

pub fn decode_sal_item(body: &str) -> Result<ParsedSymbol, String> {
    match parse_item(body) {
        Ok(item) => {
            let sc = extract_contract(&item);
            Ok(ParsedSymbol {
                ok: true,
                kind: Some(item.kind_name().to_string()),
                namespace: Some(item.namespace().to_string()),
                display_name: Some(item.qualified_name()),
                // @sace-calls visibility_label
                visibility: Some(visibility_label(&item).to_string()),
                contract: Some(Contract::new(LANGUAGE, sc.surface)),
                doc: Some(String::new()),
                syntax_error: None,
            })
        }
        Err(e) => Ok(ParsedSymbol {
            ok: false,
            syntax_error: Some(SyntaxError {
                line: e.line,
                message: e.message,
            }),
            ..ParsedSymbol::default()
        }),
    }
}
