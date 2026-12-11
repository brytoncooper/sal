//! Shared heap handles and the borrowed-storage guards built on them.
//!
//! `List<T>`, `String`, `Bytes`, the other containers and `Own<T>` are handles: copying one
//! (`let ys = xs`, `ys = xs`, a pattern binding, a call that returns its argument) shares
//! the same storage. Copies are linked into alias groups, so a slice borrowing one alias
//! blocks mutation, drops and moves through every other alias. Handle-typed parameters may
//! alias each other at the call site and are linked up front. Slice temporaries written as
//! call arguments borrow their storage while the call's other arguments are evaluated, and
//! allocating callees may free or grow a handle they only `read`.

use super::FnChecker;
use super::exprs::collect_expr_root_vars;
use super::generic_calls::POLY_BUILTINS;
use crate::ast::{CallArg, Expr, FnSig, ParamMode, TypeExpr};
use crate::builtins::lookup_builtin;
use std::collections::BTreeSet;

/// Builtins whose handle result is freshly allocated rather than copied from an argument.
const FRESH_HANDLE_BUILTINS: [&str; 13] = [
    "listNew", "listClone", "mapNew", "mapClone", "setNew", "setClone", "queueNew", "queueClone",
    "poolNew", "poolNewBounded", "stringConcat", "stringSlice", "bytesNew",
];

/// Builtins that grow, shrink, overwrite or free the handle passed as their first argument.
pub(super) const HANDLE_MUTATORS: [&str; 17] = [
    "listPush", "listSet", "listDrop", "mapSet", "mapRemove", "mapDrop", "setInsert", "setRemove",
    "setDrop", "queuePush", "queuePop", "queueDrop", "poolAlloc", "poolSet", "poolFree", "bytesPush",
    "bytesSet",
];

fn allocates_fresh_handle(value: &Expr) -> bool {
    matches!(value, Expr::Call { callee, .. } if FRESH_HANDLE_BUILTINS.contains(&callee.as_str()))
}

impl FnChecker<'_> {
    fn link_handles(&mut self, a: u64, b: u64) {
        if a != b {
            self.handle_aliases.entry(a).or_default().insert(b);
            self.handle_aliases.entry(b).or_default().insert(a);
        }
    }

    /// Every binding id that may share heap storage with binding `id` (itself included).
    pub(super) fn handle_alias_closure(&self, id: u64) -> BTreeSet<u64> {
        let mut seen = BTreeSet::from([id]);
        let mut stack = vec![id];
        while let Some(cur) = stack.pop() {
            for next in self.handle_aliases.get(&cur).into_iter().flatten() {
                if seen.insert(*next) {
                    stack.push(*next);
                }
            }
        }
        seen
    }

    /// Handle-holding parameters may be the same caller handle (`f(xs, xs)`).
    // @sace-calls holds_heap_handle
    // @sace-calls link_handles
    pub(super) fn link_handle_params(&mut self) {
        let ids: Vec<u64> = self
            .sig
            .params
            .iter()
            .filter(|p| self.table.holds_heap_handle(&p.ty))
            .filter_map(|p| self.locals.get(&p.name).map(|b| b.id))
            .collect();
        for pair in ids.windows(2) {
            if let [a, b] = pair {
                self.link_handles(*a, *b);
            }
        }
    }

    /// Binding `id` of type `ty` now holds whatever handles `value` mentions, unless `value`
    /// allocates a fresh one.
    // @sace-calls allocates_fresh_handle
    // @sace-calls collect_expr_root_vars
    // @sace-calls link_handles
    pub(super) fn note_handle_copy(&mut self, id: u64, ty: &TypeExpr, value: &Expr) {
        if !self.table.holds_heap_handle(ty) || allocates_fresh_handle(value) {
            return;
        }
        let mut roots = BTreeSet::new();
        collect_expr_root_vars(value, &mut roots);
        let sources: Vec<u64> = roots
            .iter()
            .filter_map(|root| self.locals.get(root))
            .filter(|b| self.table.holds_heap_handle(&b.ty))
            .map(|b| b.id)
            .collect();
        for source in sources {
            self.link_handles(id, source);
        }
    }

    /// Pattern bindings from `first_id` on copy handles out of the scrutinee.
    // @sace-calls note_handle_copy
    pub(super) fn note_pattern_handles(&mut self, first_id: u64, scrutinee: &Expr) {
        let bound: Vec<(u64, TypeExpr)> =
            self.locals.values().filter(|b| b.id >= first_id).map(|b| (b.id, b.ty.clone())).collect();
        for (id, ty) in bound {
            self.note_handle_copy(id, &ty, scrutinee);
        }
    }

    /// A user, `extern` or interface callee with `effects [alloc]` may free or grow a handle
    /// it receives as `read`; no live slice may borrow the argument's storage meanwhile.
    // @sace-calls check_not_borrowed
    pub(super) fn check_alloc_callee_arg(&mut self, sig: &FnSig, arg: &CallArg, mode: ParamMode, ty: &TypeExpr) {
        let builtin = lookup_builtin(&sig.name).is_some() || POLY_BUILTINS.contains(&sig.name.as_str());
        let user = self.table.functions.contains_key(&sig.name) || !builtin;
        if mode != ParamMode::Read || !user || !sig.effects.effects.contains("alloc") || !self.table.holds_heap_handle(ty) {
            return;
        }
        let mut roots = BTreeSet::new();
        collect_expr_root_vars(&arg.expr, &mut roots);
        let action = format!("pass to allocating `{}`", sig.name);
        for root in &roots {
            self.check_not_borrowed(root, arg.span, &action);
        }
    }
}
