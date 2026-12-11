//! Declaration checks for (possibly generic) `record` and `choice` items, including the
//! value-cycle rule: a recursive type is accepted only when every cycle passes through an
//! indirection (`Own<T>`, `List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, `Pool<T>`).

use super::{Diagnostic, SymbolTable, diag, table};
use crate::ast::{ChoiceDecl, Field, RecordDecl, TypeExpr};
use std::collections::BTreeSet;

/// Upper bound on distinct types expanded while searching for a direct value cycle.
const MAX_CYCLE_TYPES: usize = 1024;

/// Built-in constructors that store their arguments behind a heap indirection.
fn is_indirection(name: &str) -> bool {
    matches!(name, "Own" | "List" | "Map" | "Set" | "Queue" | "Pool" | "Id" | "Slice")
}

fn head_name(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Named(n) | TypeExpr::Generic { name: n, .. } => Some(n),
        TypeExpr::Array { .. } | TypeExpr::Fn { .. } => None,
    }
}

/// Types stored inline (without indirection) in a value of type `ty`.
// @sace-calls is_indirection
// @sace-calls contained_types
fn direct_children(table: &SymbolTable, ty: &TypeExpr) -> Vec<TypeExpr> {
    match ty {
        TypeExpr::Generic { name, .. } if is_indirection(name) => Vec::new(),
        _ => table.contained_types(ty),
    }
}

/// True when a value of declaration `name` would directly contain itself (infinite size).
// @sace-calls direct_children
// @sace-calls head_name
// @sace-calls decl_self_type
fn has_direct_value_cycle(table: &SymbolTable, name: &str, params: &[String]) -> bool {
    let start = SymbolTable::decl_self_type(name, params);
    let mut seen: BTreeSet<TypeExpr> = BTreeSet::new();
    let mut stack = direct_children(table, &start);
    while let Some(cur) = stack.pop() {
        if head_name(&cur) == Some(name) {
            return true;
        }
        if seen.contains(&cur) {
            continue;
        }
        if seen.len() >= MAX_CYCLE_TYPES {
            return true;
        }
        stack.extend(direct_children(table, &cur));
        seen.insert(cur);
    }
    false
}

fn check_cycle(owner: &str, params: &[String], span: crate::ast::Span, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    if has_direct_value_cycle(table, owner, params) {
        diags.push(diag(
            owner,
            span,
            format!("recursive type `{owner}` contains itself without indirection (infinite size)"),
            Some("break the cycle with `Own<T>` or a container (`List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, `Pool<T>`)".to_string()),
        ));
    }
}

/// Field types of a declaration: known under its type-parameter scope, never a borrowed
/// `Slice<T>` / `StrSlice`, and well-formed (an opaque `k` is not a hashable `Map` key).
fn check_field_type(owner: &str, field: &Field, label: &str, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    if !table.is_valid_type(&field.ty) {
        diags.push(table::unknown_type_diag(
            owner,
            field.span,
            format!("unknown type `{}` on {label} `{}`", field.ty, field.name),
            &field.ty,
        ));
    } else if !table.type_may_escape(&field.ty) {
        diags.push(diag(
            owner,
            field.span,
            format!("{label} `{}: {}` cannot hold a borrowed `Slice`/`StrSlice` (non-escaping view)", field.name, field.ty),
            Some("store an owned `List<T>`, `Array<T, N>` or `String` instead".to_string()),
        ));
    } else if let Some(why) = table.type_wf_violation(&field.ty) {
        // @sace-calls type_wf_violation
        diags.push(diag(owner, field.span, format!("invalid type on {label} `{}`: {why}", field.name), None));
    }
}

// @sace-calls check_field_type
// @sace-calls check_cycle
// @sace-calls scoped_for_decl
pub(super) fn check_record_decl(r: &RecordDecl, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    let table = &table.scoped_for_decl(&r.type_params);
    let mut seen = BTreeSet::new();
    for f in &r.fields {
        if !seen.insert(&f.name) {
            diags.push(diag(&r.name, f.span, format!("duplicate field `{}` in record `{}`", f.name, r.name), None));
        }
        check_field_type(&r.name, f, "field", table, diags);
        if table.is_valid_type(&f.ty) && !r.is_must && table.is_must_type(&f.ty) {
            diags.push(diag(
                &r.name,
                f.span,
                format!("non-linear record `{}` cannot contain linear `must` field `{}: {}`", r.name, f.name, f.ty),
                Some(format!("declare `{}` as `must record {}`", r.name, r.name)),
            ));
        }
    }
    check_cycle(&r.name, &r.type_params, r.span, table, diags);
}

// @sace-calls check_field_type
// @sace-calls check_cycle
// @sace-calls scoped_for_decl
pub(super) fn check_choice_decl(c: &ChoiceDecl, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    let table = &table.scoped_for_decl(&c.type_params);
    let mut seen = BTreeSet::new();
    for v in &c.variants {
        if !seen.insert(&v.name) {
            diags.push(diag(&c.name, v.span, format!("duplicate variant `{}` in choice `{}`", v.name, c.name), None));
        }
        let mut seen_fields = BTreeSet::new();
        for f in &v.fields {
            if !seen_fields.insert(&f.name) {
                diags.push(diag(
                    &c.name,
                    f.span,
                    format!("duplicate field `{}` in variant `{}` of choice `{}`", f.name, v.name, c.name),
                    None,
                ));
            }
            check_field_type(&c.name, f, "variant field", table, diags);
        }
    }
    check_cycle(&c.name, &c.type_params, c.span, table, diags);
}
