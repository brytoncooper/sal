//! Call-site type inference mirroring the checker (explicit type arguments, the contextual
//! type, then argument unification) plus the checker's literal and operand typing rules.

use super::mangle::canon;
use super::{MonoError, MonoResult};
use sal_core::ast::{Expr, TypeExpr};
use sal_core::checker::SymbolTable;
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// The checker's internal bottom type of diverging branches.
pub(crate) const NEVER: &str = "<never>";

pub(crate) fn diverges(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named(name) if name == NEVER)
}

// @sace-calls named
pub(crate) fn never_ty() -> TypeExpr {
    TypeExpr::named(NEVER)
}

/// True for `Int`, `Int8` .. `UInt64` (not units).
pub(crate) fn is_integer(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named(name) if IntWidth::from_type_name(name).is_some())
}

/// Type of an integer literal under the contextual type `expected`.
// @sace-calls canon
// @sace-calls named
pub(crate) fn int_literal_type(expected: Option<&TypeExpr>) -> TypeExpr {
    match expected {
        Some(TypeExpr::Named(name)) if IntWidth::from_type_name(name).is_some() || name == "Decimal" => {
            canon(&TypeExpr::named(name))
        }
        _ => TypeExpr::named("Int"),
    }
}

/// Type of a float literal under the contextual type `expected`.
// @sace-calls canon
// @sace-calls named
pub(crate) fn float_literal_type(expected: Option<&TypeExpr>) -> TypeExpr {
    match expected {
        Some(TypeExpr::Named(name)) if matches!(name.as_str(), "Decimal" | "Float32" | "Float" | "Float64") => {
            canon(&TypeExpr::named(name))
        }
        _ => TypeExpr::named("Float"),
    }
}

/// The checker's operand priority: the higher-priority side is typed second, with its
/// sibling's type as the contextual type (`None == x`, `5 == y`, `[1] == arr`).
pub(crate) fn operand_priority(expr: &Expr) -> u8 {
    match expr {
        Expr::Var(name, _) if name == "None" => 2,
        Expr::Call { callee, .. } if matches!(callee.as_str(), "None" | "Ok" | "Err") => 2,
        Expr::Call { callee, args, .. } if callee == "Some" => args.iter().map(|a| operand_priority(&a.expr)).max().unwrap_or(0),
        _ if expr.is_untyped_numeric() => 1,
        Expr::ArrayLit { elements, .. } => elements.iter().map(operand_priority).min().unwrap_or(0),
        _ => 0,
    }
}

/// `T` of `Option<T>`.
pub(crate) fn option_payload(ty: Option<&TypeExpr>) -> Option<TypeExpr> {
    match ty {
        Some(TypeExpr::Generic { name, args }) if name == "Option" && args.len() == 1 => Some(args[0].clone()),
        _ => None,
    }
}

/// `(T, E)` of `Result<T, E>`.
pub(crate) fn result_payloads(ty: Option<&TypeExpr>) -> Option<(TypeExpr, TypeExpr)> {
    match ty {
        Some(TypeExpr::Generic { name, args }) if name == "Result" && args.len() == 2 => {
            Some((args[0].clone(), args[1].clone()))
        }
        _ => None,
    }
}

/// Inference state for one generic callee.
#[derive(Debug, Clone, Default)]
pub(crate) struct Infer {
    vars: Vec<String>,
    subst: BTreeMap<String, TypeExpr>,
}

impl Infer {
    // @sace-calls new
    pub(crate) fn over(vars: &[String]) -> Self {
        Self { vars: vars.to_vec(), subst: BTreeMap::new() }
    }

    // @sace-calls canon
    pub(crate) fn bind(&mut self, var: &str, ty: TypeExpr) {
        self.subst.insert(var.to_string(), canon(&ty));
    }

    /// `ty` instantiated, or `None` while one of its variables is unbound.
    // @sace-calls canon
    // @sace-calls new
    pub(crate) fn instantiate(&self, ty: &TypeExpr) -> Option<TypeExpr> {
        let mut found = Vec::new();
        ty.collect_type_params(&mut found);
        found
            .iter()
            .all(|v| !self.vars.contains(v) || self.subst.contains_key(v))
            .then(|| canon(&ty.substitute(&self.subst)))
    }

    /// `ty` fully instantiated (an error names the first unbound variable).
    // @sace-calls instantiate
    // @sace-calls ty
    pub(crate) fn apply(&self, symbol: &str, ty: &TypeExpr) -> MonoResult<TypeExpr> {
        self.instantiate(ty).ok_or_else(|| MonoError::ty(symbol, format!("cannot infer the type arguments of `{ty}`")))
    }

    /// The bound type arguments, in declaration order.
    // @sace-calls ty
    pub(crate) fn args(&self, symbol: &str) -> MonoResult<Vec<TypeExpr>> {
        self.vars
            .iter()
            .map(|v| self.subst.get(v).cloned().ok_or_else(|| MonoError::ty(symbol, format!("cannot infer type parameter `{v}`"))))
            .collect()
    }

    /// Unifies the callee-side `pattern` with the caller-side `actual`, binding variables.
    // @sace-calls canon
    // @sace-calls diverges
    pub(crate) fn unify_with(&mut self, table: &SymbolTable, pattern: &TypeExpr, actual: &TypeExpr) -> bool {
        if diverges(actual) {
            return true;
        }
        match (pattern, actual) {
            (TypeExpr::Named(v), _) if self.vars.contains(v) => match self.subst.get(v) {
                Some(bound) => table.types_equal(bound, actual),
                None => {
                    self.subst.insert(v.clone(), canon(actual));
                    true
                }
            },
            (TypeExpr::Generic { name: pn, args: pa }, TypeExpr::Generic { name: an, args: aa }) => {
                pn == an && pa.len() == aa.len() && pa.iter().zip(aa).all(|(p, a)| self.unify_with(table, p, a))
            }
            (TypeExpr::Array { elem: pe, size: ps }, TypeExpr::Array { elem: ae, size: asz }) => {
                ps == asz && self.unify_with(table, pe, ae)
            }
            (TypeExpr::Fn { params: pp, ret: pr, .. }, TypeExpr::Fn { params: ap, ret: ar, .. }) => {
                pp.len() == ap.len()
                    && pp.iter().zip(ap).all(|(p, a)| p.mode == a.mode && self.unify_with(table, &p.ty, &a.ty))
                    && self.unify_with(table, pr, ar)
            }
            _ => table.types_equal(pattern, actual),
        }
    }
}
