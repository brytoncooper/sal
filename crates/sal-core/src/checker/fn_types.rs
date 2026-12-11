//! Function-type subtyping (`Fn` / `FnOnce`, effect widening) and the signatures calls
//! through function values are checked against.
//!
//! A function value of type `actual` may stand where `expected` is wanted when both have
//! the same parameter modes and types and the same result, `actual`'s effects are a subset
//! of `expected`'s, and `actual` is single-use only if `expected` is: `Fn` widens to
//! `FnOnce`, never the reverse. Every value-flow position uses this one relation: `let`,
//! assignment, `return`, constructor fields, array elements, call arguments and the join of
//! `if` / `match` branch values.
//!
//! Higher-order calls follow `SuspendPoly.lean`: a function is checked once against the
//! declared types of its non-escaping (`read`) callback parameters, and each call
//! `ho(cb)` is charged `instSig(ho, cb) = sig(ho) ∪ sig(cb)` at the call site. So a callback
//! whose effects exceed the parameter's declared effects is accepted exactly when the caller
//! declares them. Escaping callbacks (`take`, stored, returned) keep strict effect subtyping.

use super::branch_expr::is_never;
use super::{FnChecker, SymbolTable};
use crate::ast::{CallArg, EffectSet, Expr, FnSig, Param, ParamMode, Span, TypeExpr, Visibility};

/// The signature a call through a function value of type `ty` is checked against.
pub(super) fn fn_value_sig(name: &str, ty: &TypeExpr, span: Span) -> Option<FnSig> {
    let TypeExpr::Fn { params, ret, effects, .. } = ty else { return None };
    Some(FnSig {
        name: name.to_string(),
        type_params: Vec::new(),
        params: params
            .iter()
            .enumerate()
            .map(|(i, p)| Param { mode: p.mode, name: format!("arg{}", i + 1), ty: p.ty.clone(), span })
            .collect(),
        ret: ret.as_ref().clone(),
        effects: effects.as_ref().clone(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span,
    })
}

/// A single-use `FnOnce` function type.
pub(super) fn is_once(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Fn { once: true, .. })
}

impl SymbolTable {
    /// `actual` and `expected` are function types of the same shape: equal parameter modes
    /// and types and an equal result, whatever their effects and single-use flags.
    pub(super) fn same_fn_shape(&self, actual: &TypeExpr, expected: &TypeExpr) -> bool {
        match (actual, expected) {
            (TypeExpr::Fn { params: pa, ret: ra, .. }, TypeExpr::Fn { params: pe, ret: re, .. }) => {
                pa.len() == pe.len()
                    && pa.iter().zip(pe).all(|(a, e)| a.mode == e.mode && self.types_equal(&a.ty, &e.ty))
                    && self.types_equal(ra, re)
            }
            _ => false,
        }
    }

    /// `actual` may be passed where `expected` is wanted: the same type, or a function type
    /// with identical parameters and result whose effects are a subset and which is
    /// single-use only if `expected` is (`Fn` widens to `FnOnce`, never the reverse).
    // @sace-calls same_fn_shape
    pub(super) fn type_assignable(&self, actual: &TypeExpr, expected: &TypeExpr) -> bool {
        match (actual, expected) {
            (
                TypeExpr::Fn { effects: ea, once: oa, .. },
                TypeExpr::Fn { effects: ee, once: oe, .. },
            ) => self.same_fn_shape(actual, expected) && ea.is_subset_of(ee) && (!oa || *oe),
            _ => self.types_equal(actual, expected),
        }
    }

    /// The least common type of two values flowing to one place (branch results, array
    /// elements): the wider of the two when one is assignable to the other. The diverging
    /// `Never` type joins with anything as the other type.
    // @sace-calls type_assignable
    // @sace-calls is_never
    pub(super) fn type_join(&self, a: &TypeExpr, b: &TypeExpr) -> Option<TypeExpr> {
        if is_never(a) {
            return Some(b.clone());
        }
        if is_never(b) || self.type_assignable(b, a) {
            return Some(a.clone());
        }
        self.type_assignable(a, b).then(|| b.clone())
    }
}

/// A non-escaping callback parameter: a `read` parameter declared with a function type
/// (an opaque type parameter `a` or a `take` / `edit` callback does not qualify).
pub(super) fn is_ho_param(param: &Param) -> bool {
    param.mode == ParamMode::Read && matches!(param.ty, TypeExpr::Fn { .. })
}

/// `actual` with its effects clamped to `pattern`'s, so generic inference binds type
/// parameters by shape alone; the effects are then charged by `check_arg_assignable`.
pub(super) fn clamp_effects(actual: &TypeExpr, pattern: &TypeExpr) -> TypeExpr {
    match (actual, pattern) {
        (TypeExpr::Fn { params, ret, effects, once }, TypeExpr::Fn { effects: allowed, .. }) => TypeExpr::Fn {
            params: params.clone(),
            ret: ret.clone(),
            effects: Box::new(EffectSet { effects: effects.effects.intersection(&allowed.effects).cloned().collect() }),
            once: *once,
        },
        _ => actual.clone(),
    }
}

impl FnChecker<'_> {
    /// Checks argument type `actual` against the (instantiated) parameter type `want`. A
    /// callback for a non-escaping `read` function parameter need only match its shape: its
    /// whole effect set is charged to this call (`SuspendPoly`), except when forwarding this
    /// function's own borrowed callback, whose declared effects were charged where it was
    /// created, so only effects beyond `want`'s are charged then.
    // @sace-calls is_ho_param
    // @sace-calls same_fn_shape
    // @sace-calls type_assignable
    // @sace-calls is_own_param
    // @sace-calls inst_ho_effects
    // @sace-calls may_suspend
    pub(super) fn check_arg_assignable(&mut self, sig: &FnSig, arg: &CallArg, param: &Param, actual: &TypeExpr, want: &TypeExpr) {
        let assignable = self.table.type_assignable(actual, want);
        let mismatch = format!("argument `{}` to `{}` expects `{want}`, got `{actual}`", param.name, sig.name);
        let (TypeExpr::Fn { effects: cb, once: oa, .. }, TypeExpr::Fn { effects: declared, once: oe, .. }) = (actual, want) else {
            if !assignable {
                self.push(arg.span, mismatch, None);
            }
            return;
        };
        if !is_ho_param(param) || !self.table.same_fn_shape(actual, want) || (*oa && !*oe) {
            if !assignable {
                self.push(arg.span, mismatch, None);
            }
            return;
        }
        let forwarded = match &arg.expr {
            Expr::Var(name, _) => self.locals.get(name).is_some_and(|b| self.is_own_param(name, b)),
            _ => false,
        };
        let charged = if forwarded {
            EffectSet { effects: cb.effects.difference(&declared.effects).cloned().collect() }
        } else {
            cb.as_ref().clone()
        };
        let inst = SymbolTable::inst_ho_effects(&sig.effects, &charged);
        let (have, own) = (&self.sig.effects.effects, &sig.effects.effects);
        let missing: Vec<&String> = inst.effects.iter().filter(|e| !have.contains(*e) && !own.contains(*e)).collect();
        if missing.is_empty() {
            return;
        }
        let suspend = if SymbolTable::may_suspend(&inst) && !SymbolTable::may_suspend(&self.sig.effects) { " and may suspend" } else { "" };
        let prefix = if assignable { String::new() } else { format!("{mismatch}: ") };
        let message = format!(
            "{prefix}higher-order effect violation: `{}` (effects {}) passes a callback with effects {charged} to `{}`, so the call has effects {inst}{suspend}; missing {missing:?}",
            self.sig.name, self.sig.effects, sig.name
        );
        let hint = format!("add the callback's effects to `{}` or pass a callback within `{want}`", self.sig.name);
        self.push(arg.span, message, Some(hint));
    }
}
