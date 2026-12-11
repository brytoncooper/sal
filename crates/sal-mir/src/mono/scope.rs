//! Lexical scopes of one function body being rewritten.
//!
//! Every name in scope is either a typed local or a statically known closure (Mode A, see
//! `closures_spec` and `closures_let`), held in one stack of scopes: a parameter, `let`, loop
//! variable or pattern binding shadows a known closure of the same name (and a known closure
//! bound later shadows a local), and both end with their block, so a shadowed `cb` is never
//! called or captured through its old binding. Also: fresh synthesized locals and the nesting
//! guard.

use super::MonoResult;
use super::closures::Bound;
use super::expr::FnCx;
use sal_core::ast::TypeExpr;
use std::collections::{BTreeMap, BTreeSet};

/// Combined statement / expression nesting limit (the checker caps expressions at 128).
const MAX_DEPTH: usize = 256;

/// What one name in scope denotes.
#[derive(Debug, Clone)]
pub(crate) enum Slot {
    /// A local of this concrete source type.
    Local(TypeExpr),
    /// A statically known closure: a call is a direct call of its lifted function.
    Known(Bound),
}

impl FnCx<'_> {
    /// Never hand out any of `names` (the user's own `__sal_` identifiers) from [`Self::fresh`].
    pub(crate) fn reserve(&mut self, names: BTreeSet<String>) {
        self.taken.extend(names);
    }

    /// The innermost binding of `name`.
    fn slot(&self, name: &str) -> Option<&Slot> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name))
    }

    /// Binds the local `name` in the innermost scope (shadowing a known closure).
    pub(crate) fn bind(&mut self, name: &str, ty: TypeExpr) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), Slot::Local(ty));
        }
    }

    /// Binds `name` to a statically known closure in the innermost scope.
    pub(crate) fn bind_known(&mut self, name: &str, bound: Bound) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), Slot::Known(bound));
        }
    }

    /// The type of `name` when its innermost binding is a local.
    // @sace-calls slot
    pub(crate) fn local(&self, name: &str) -> Option<TypeExpr> {
        match self.slot(name) {
            Some(Slot::Local(ty)) => Some(ty.clone()),
            _ => None,
        }
    }

    /// The closure `name` denotes when its innermost binding is a known closure.
    // @sace-calls slot
    pub(crate) fn known_bound(&self, name: &str) -> Option<Bound> {
        match self.slot(name) {
            Some(Slot::Known(bound)) => Some(bound.clone()),
            _ => None,
        }
    }

    // @sace-calls new
    pub(crate) fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    pub(crate) fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    /// A fresh local name (the `__sal_` prefix is reserved for synthesized code) that is neither
    /// in scope nor written anywhere in the user's function, so it can never capture a user name.
    // @sace-calls slot
    pub(crate) fn fresh(&mut self) -> String {
        loop {
            self.fresh += 1;
            let name = format!("__sal_v{}", self.fresh);
            if !self.taken.contains(&name) && self.slot(&name).is_none() {
                return name;
            }
        }
    }

    /// Enters one nesting level, failing cleanly on pathological depth.
    // @sace-calls err
    pub(crate) fn enter(&mut self) -> MonoResult<()> {
        if self.depth >= MAX_DEPTH {
            return Err(self.err(format!("nesting deeper than {MAX_DEPTH} levels")));
        }
        self.depth += 1;
        Ok(())
    }

    pub(crate) fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }
}
