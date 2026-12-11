//! Phase 1.1.1 AST pre-pass shared by all seven source emitters.
//!
//! [`prepare_module_for_emit`] resolves logical namespaces, drops interpreter-only
//! `test` items, mangles every qualified name into a plain ASCII identifier, hoists
//! contract clauses holding branch expressions into helper functions
//! ([`super::p111_contract`]) and then hands each function to [`super::p111_branch`],
//! which lowers expression-valued `if`/`match` and `for` ranges into statements every
//! emitter already understands.
//!
//! Mangling is exactly the native object-file scheme of SAL-MIR / LLVM / Cranelift AOT
//! ([`crate::mir::mangle_symbol`]), so `sal emit c --header` links against `sal build`:
//! * a qualified name `a::b` becomes `sal_ns_` + length-prefixed segments (`sal_ns_1a1b`);
//! * a plain name that already starts with `sal_ns_` is escaped the same way (bijective);
//! * every other name is left untouched;
//! * an `extern` keeps its bare C name (`ffi::puts` links as `puts`), as in `sal build`.

#![forbid(unsafe_code)]

use super::common::{EmitContext, unsupported};
use super::EmitError;
use super::p111_branch::lower_fn;
use super::p111_contract::{function_names, hoist_contract_branches};
use super::p111_walk::is_loose;
use crate::mir::{extern_symbol, mangle_symbol};
use sal_core::ast::{
    CallArg, ContractClause, Expr, FnSig, Item, MatchArm, Module, Pattern, Stmt, TypeExpr,
};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

/// Qualified names of `extern` functions (called by their bare C symbol).
type Externs = BTreeSet<String>;

/// The target-safe spelling of a SAL identifier; `None` when it is already safe.
pub(crate) fn mangle_name(name: &str) -> Option<String> {
    let mangled = mangle_symbol(name);
    (mangled != name).then_some(mangled)
}

fn mangle(name: &mut String) {
    if let Some(mangled) = mangle_name(name) {
        *name = mangled;
    }
}

fn mangle_ty(ty: &mut TypeExpr) {
    match ty {
        TypeExpr::Named(name) => mangle(name),
        TypeExpr::Generic { name, args } => {
            mangle(name);
            args.iter_mut().for_each(mangle_ty);
        }
        TypeExpr::Array { elem, .. } => mangle_ty(elem),
    }
}

fn mangle_sig(sig: &mut FnSig) {
    mangle(&mut sig.name);
    for param in &mut sig.params {
        mangle(&mut param.name);
        mangle_ty(&mut param.ty);
    }
    mangle_ty(&mut sig.ret);
}

fn mangle_args(args: &mut [CallArg], ex: &Externs) {
    args.iter_mut().for_each(|arg| mangle_expr(&mut arg.expr, ex));
}

fn mangle_expr(expr: &mut Expr, ex: &Externs) {
    match expr {
        Expr::Var(name, _) => mangle(name),
        Expr::Call { callee, args, .. } => {
            if ex.contains(callee.as_str()) {
                *callee = extern_symbol(callee).to_string();
            } else {
                mangle(callee);
            }
            mangle_args(args, ex);
        }
        Expr::UnitWrap { expr, unit, .. } => {
            mangle(unit);
            mangle_expr(expr, ex);
        }
        Expr::Cast { expr, ty, .. } => {
            mangle_ty(ty);
            mangle_expr(expr, ex);
        }
        Expr::Unary { expr, .. } | Expr::Old { expr, .. } | Expr::Try { expr, .. } => mangle_expr(expr, ex),
        Expr::FieldAccess { base, .. } => mangle_expr(base, ex),
        Expr::Binary { lhs, rhs, .. } => {
            mangle_expr(lhs, ex);
            mangle_expr(rhs, ex);
        }
        Expr::MethodCall { receiver, method, args, .. } => {
            mangle(method);
            mangle_expr(receiver, ex);
            mangle_args(args, ex);
        }
        Expr::If { cond, then_body, else_body, .. } => {
            mangle_expr(cond, ex);
            mangle_stmts(then_body, ex);
            mangle_stmts(else_body, ex);
        }
        Expr::Match { scrutinee, arms, .. } => {
            mangle_expr(scrutinee, ex);
            mangle_arms(arms, ex);
        }
        Expr::ArrayLit { elements, .. } => elements.iter_mut().for_each(|e| mangle_expr(e, ex)),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => {}
    }
}

fn mangle_arms(arms: &mut [MatchArm], ex: &Externs) {
    for arm in arms {
        if let Pattern::Variant { name, bindings } = &mut arm.pattern {
            mangle(name);
            bindings.iter_mut().for_each(mangle);
        }
        mangle_stmts(&mut arm.body, ex);
    }
}

fn mangle_stmts(stmts: &mut [Stmt], ex: &Externs) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                mangle(name);
                if let Some(ty) = ty {
                    mangle_ty(ty);
                }
                mangle_expr(value, ex);
            }
            Stmt::Assign { target, value, .. } => {
                mangle_expr(target, ex);
                mangle_expr(value, ex);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                mangle_expr(cond, ex);
                mangle_stmts(then_body, ex);
                mangle_stmts(else_body, ex);
            }
            Stmt::While { cond, body, .. } => {
                mangle_expr(cond, ex);
                mangle_stmts(body, ex);
            }
            Stmt::ForRange { var, start, end, body, .. } => {
                mangle(var);
                mangle_expr(start, ex);
                mangle_expr(end, ex);
                mangle_stmts(body, ex);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                mangle_expr(scrutinee, ex);
                mangle_arms(arms, ex);
            }
            Stmt::Return { value: Some(value), .. } | Stmt::Expr { expr: value, .. } => mangle_expr(value, ex),
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

fn mangle_item(item: &mut Item, ex: &Externs) {
    match item {
        Item::Unit(unit) => {
            mangle(&mut unit.name);
            mangle_ty(&mut unit.base);
        }
        Item::Record(record) => {
            mangle(&mut record.name);
            record.fields.iter_mut().for_each(|field| mangle_ty(&mut field.ty));
        }
        Item::Choice(choice) => {
            mangle(&mut choice.name);
            for variant in &mut choice.variants {
                mangle(&mut variant.name);
                variant.fields.iter_mut().for_each(|field| mangle_ty(&mut field.ty));
            }
        }
        Item::Interface(iface) => {
            mangle(&mut iface.name);
            iface.methods.iter_mut().for_each(mangle_sig);
        }
        Item::Fn(function) => {
            mangle_sig(&mut function.sig);
            for clause in &mut function.contracts {
                let (ContractClause::Requires(expr, _) | ContractClause::Ensures(expr, _)) = clause;
                mangle_expr(expr, ex);
            }
            mangle_stmts(&mut function.body, ex);
        }
        Item::ExternFn(sig) => {
            sig.name = extern_symbol(&sig.name).to_string();
            for param in &mut sig.params {
                mangle(&mut param.name);
                mangle_ty(&mut param.ty);
            }
            mangle_ty(&mut sig.ret);
        }
        Item::Test(test) => mangle_stmts(&mut test.body, ex),
    }
}

impl EmitContext {
    /// `Array<T, N>` of an array literal, typed by its first explicitly typed element.
    pub(crate) fn infer_array_lit(
        &self,
        elements: &[Expr],
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        let typed = elements.iter().find(|e| !e.is_untyped_numeric()).or_else(|| elements.first())?;
        let elem = self.infer_expr_type(typed, locals)?;
        Some(TypeExpr::Array { elem: Box::new(elem), size: elements.len() })
    }

    /// Result types of the Phase 1.1.1 builtins (`arraySet`, asserts, rotates).
    pub(crate) fn infer_p111_call(
        &self,
        callee: &str,
        args: &[CallArg],
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        match (callee, args) {
            ("arraySet" | "assert" | "assertEq", _) => Some(TypeExpr::unit()),
            ("rotateLeft" | "rotateRight", [value, _]) => self.infer_expr_type(&value.expr, locals),
            // @sace-calls infer_view_call
            _ => self.infer_view_call(callee, args, locals),
        }
    }

    /// Value type of `rotateLeft` / `rotateRight`: the value's own type, else an integer
    /// `expected` type (`let x: UInt8 = rotateRight(1, 1)` rotates in 8 bits), else `Int`.
    // @sace-calls is_loose
    pub(crate) fn rotate_type(&self, value: &Expr, expected: Option<&TypeExpr>, locals: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        let fallback = expected.filter(|t| self.int_width(t).is_some()).cloned().unwrap_or_else(|| TypeExpr::named("Int"));
        if is_loose(value) { fallback } else { self.typed_or(value, &fallback, locals) }
    }

    /// Type of `expr`, or `fallback` for an untyped numeric literal (or an unknown type).
    pub(crate) fn typed_or(&self, expr: &Expr, fallback: &TypeExpr, locals: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        if expr.is_untyped_numeric() {
            return fallback.clone();
        }
        self.infer_expr_type(expr, locals).unwrap_or_else(|| fallback.clone())
    }

    /// Element type and length of a fixed-size `Array<T, N>` (through aliases).
    pub(crate) fn array_parts(&self, ty: &TypeExpr) -> Option<(TypeExpr, usize)> {
        match self.resolve_base(ty) {
            TypeExpr::Array { elem, size } => Some(((**elem).clone(), *size)),
            _ => None,
        }
    }

    /// Integer width of `ty`, or an `unsupported` error naming the operation.
    pub(crate) fn require_int(&self, ty: &TypeExpr, target: &'static str, what: &str) -> Result<IntWidth, EmitError> {
        self.int_width(ty).ok_or_else(|| unsupported(target, format!("{what} on non-integer `{ty}`")))
    }
}

/// Resolves namespaces and monomorphizes generics / `Option` / `Result` / `try` / structural
/// `Eq` / `Ord` / `Hash` ([`crate::mono`]), strips `test` items, mangles qualified names, hoists branchy
/// contract clauses and lowers branch expressions and `for` ranges, yielding a module
/// every emitter can consume.
// @sace-calls mangle_item
// @sace-calls lower_fn
// @sace-calls hoist_contract_branches
// @sace-calls function_names
// @sace-calls monomorphize_module
pub(crate) fn prepare_module_for_emit(module: &Module) -> Result<Module, crate::MonoError> {
    let resolved = crate::mono::monomorphize_module(module)?;
    let mut items: Vec<Item> = resolved
        .items
        .into_iter()
        .filter(|item| !matches!(item, Item::Test(_)))
        .collect();
    let externs: Externs = items
        .iter()
        .filter_map(|item| if let Item::ExternFn(sig) = item { Some(sig.name.clone()) } else { None })
        .collect();
    items.iter_mut().for_each(|item| mangle_item(item, &externs));
    let refs: Vec<&Item> = items.iter().collect();
    let ctx = EmitContext::from_module(&refs);
    let mut taken = function_names(&items);
    let mut lowered = Vec::with_capacity(items.len());
    for item in &items {
        let Item::Fn(function) = item else {
            lowered.push(item.clone());
            continue;
        };
        let (function, helpers) = hoist_contract_branches(function, &ctx, &mut taken);
        lowered.extend(helpers.iter().map(|helper| Item::Fn(lower_fn(helper, &ctx))));
        lowered.push(Item::Fn(lower_fn(&function, &ctx)));
    }
    Ok(Module { items: lowered })
}

#[cfg(test)]
mod tests {
    use super::mangle_name;

    #[test]
    fn mangling_matches_native_symbols_and_is_injective() {
        assert_eq!(mangle_name("plain"), None);
        assert_eq!(mangle_name("bank::core::deposit").as_deref(), Some("sal_ns_4bank4core7deposit"));
        assert_eq!(mangle_name("bank::open").as_deref(), Some("sal_ns_4bank4open"));
        assert_eq!(mangle_name("a_b::c").as_deref(), Some("sal_ns_3a_b1c"));
        assert_eq!(mangle_name("sal_ns_x").as_deref(), Some("sal_ns_8sal_ns_x"));
        assert_eq!(mangle_name("sal_ns_4bank4open").as_deref(), Some("sal_ns_17sal_ns_4bank4open"));
        assert_ne!(mangle_name("a::b_c"), mangle_name("a_b::c"));
        assert_ne!(mangle_name("a::s_b"), mangle_name("a_s::b"));
        for name in ["bank::open", "a_b::c", "sal_ns_x"] {
            let mangled = mangle_name(name).unwrap_or_default();
            assert_eq!(crate::mir::demangle_symbol(&mangled).as_deref(), Some(name));
        }
    }
}
