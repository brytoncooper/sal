mod builtins;
mod calls;
mod const_eval;
mod exprs;
mod match_stmt;
mod stmts;
mod table;
mod alias;
mod arrays;
mod binary;
mod bitwise;
mod branch_expr;
mod loops;
mod resolve;
pub mod targets;

pub use builtins::builtin_fn_sig;
pub use resolve::{NameIndex, resolve_module};
pub use table::SymbolTable;

use crate::ast::{ContractClause, EffectSet, FnDecl, FnSig, Item, Module, ParamMode, Span, TypeExpr};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use thiserror::Error;

pub(super) const MAX_CHECK_DEPTH: usize = 128;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub symbol: String,
    pub line: u32,
    pub col: u32,
    pub message: String,
    pub suggestion: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("SAL check failed with {} error(s)", .diagnostics.len())]
pub struct CheckError {
    pub diagnostics: Vec<Diagnostic>,
}

/// Check an entire SAL module (strictly local per symbol against the symbol table).
pub fn check_module(module: &Module) -> Result<(), CheckError> {
    let table = SymbolTable::from_items(module.items.iter())?;
    let mut diags = Vec::new();
    for item in &module.items {
        if let Err(e) = check_symbol_against(item, &table) {
            diags.extend(e.diagnostics);
        }
    }
    if diags.is_empty() {
        Ok(())
    } else {
        Err(CheckError { diagnostics: diags })
    }
}

/// Check a single symbol strictly locally against the declared contracts in `table`.
// @sace-calls resolve_item
pub fn check_symbol_against(item: &Item, table: &SymbolTable) -> Result<(), CheckError> {
    let (resolved, mut diags) = resolve::resolve_item(item, &table.index);
    let item: &Item = &resolved;
    match item {
        Item::Unit(u) => {
            if !table.is_valid_type(&u.base) {
                diags.push(table::unknown_type_diag(
                    &u.name,
                    u.span,
                    format!("unknown base type `{}` for unit `{}`", u.base, u.name),
                    &u.base,
                ));
            } else if !table::is_primitive_numeric_type(&u.base) {
                diags.push(diag(
                    &u.name,
                    u.span,
                    format!("unit `{}` requires a numeric base type, got `{}`", u.name, u.base),
                    Some("use a numeric base type (`Int`, `Int8`..`UInt64`, `Float32`, `Float64`, `Decimal`)".to_string()),
                ));
            }
        }
        Item::Record(r) => {
            let mut seen = BTreeSet::new();
            for f in &r.fields {
                if !seen.insert(&f.name) {
                    diags.push(diag(
                        &r.name,
                        f.span,
                        format!("duplicate field `{}` in record `{}`", f.name, r.name),
                        None,
                    ));
                }
                if !table.is_valid_type(&f.ty) {
                    diags.push(table::unknown_type_diag(
                        &r.name,
                        f.span,
                        format!("unknown type `{}` on field `{}`", f.ty, f.name),
                        &f.ty,
                    ));
                } else if !r.is_must && table.is_must_type(&f.ty) {
                    diags.push(diag(
                        &r.name,
                        f.span,
                        format!(
                            "non-linear record `{}` cannot contain linear `must` field `{}: {}`",
                            r.name, f.name, f.ty
                        ),
                        Some(format!("declare `{}` as `must record {}`", r.name, r.name)),
                    ));
                }
            }
        }
        Item::Choice(c) => {
            let mut seen = BTreeSet::new();
            for v in &c.variants {
                if !seen.insert(&v.name) {
                    diags.push(diag(
                        &c.name,
                        v.span,
                        format!("duplicate variant `{}` in choice `{}`", v.name, c.name),
                        None,
                    ));
                }
                let mut seen_fields = BTreeSet::new();
                for f in &v.fields {
                    if !seen_fields.insert(&f.name) {
                        diags.push(diag(
                            &c.name,
                            f.span,
                            format!(
                                "duplicate field `{}` in variant `{}` of choice `{}`",
                                f.name, v.name, c.name
                            ),
                            None,
                        ));
                    }
                    if !table.is_valid_type(&f.ty) {
                        diags.push(table::unknown_type_diag(
                            &c.name,
                            f.span,
                            format!("unknown type `{}` on variant field `{}`", f.ty, f.name),
                            &f.ty,
                        ));
                    }
                }
            }
        }
        Item::Interface(i) => {
            for m in &i.methods {
                check_sig(&i.name, m, table, &mut diags);
            }
        }
        Item::Fn(f) => {
            check_fn(f, table, &mut diags);
        }
        Item::ExternFn(sig) => {
            check_sig(&sig.name, sig, table, &mut diags);
        }
        // A test is checked as a parameterless function returning `Unit`.
        // @sace-calls as_fn
        Item::Test(t) => check_fn(&t.as_fn(), table, &mut diags),
    }

    if diags.is_empty() {
        Ok(())
    } else {
        Err(CheckError { diagnostics: diags })
    }
}

fn check_sig(owner: &str, sig: &FnSig, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    let mut seen = BTreeSet::new();
    for p in &sig.params {
        if !seen.insert(&p.name) {
            diags.push(diag(
                owner,
                p.span,
                format!("duplicate parameter `{}`", p.name),
                None,
            ));
        }
        if !table.is_valid_type(&p.ty) {
            diags.push(table::unknown_type_diag(
                owner,
                p.span,
                format!("unknown parameter type `{}`", p.ty),
                &p.ty,
            ));
        }
    }
    if !table.is_valid_type(&sig.ret) {
        diags.push(table::unknown_type_diag(
            owner,
            sig.span,
            format!("unknown return type `{}`", sig.ret),
            &sig.ret,
        ));
    }
    for eff in &sig.effects.effects {
        if !EffectSet::is_valid_effect(eff) {
            diags.push(diag(
                owner,
                sig.span,
                format!("unknown effect `{eff}` (allowed effects: alloc, io, log, net, hw, ffi)"),
                None,
            ));
        }
    }
}

#[derive(Debug, Clone)]
pub(super) struct LocalBinding {
    pub(super) id: u64,
    pub(super) ty: TypeExpr,
    pub(super) mutable: bool,
    pub(super) is_must: bool,
    pub(super) span: Span,
}

#[derive(Debug, Clone)]
pub(super) struct ScopeState {
    pub(super) locals: BTreeMap<String, LocalBinding>,
    pub(super) moved_ids: BTreeSet<u64>,
}

pub(super) struct FnChecker<'a> {
    pub(super) symbol: &'a str,
    pub(super) sig: &'a FnSig,
    pub(super) table: &'a SymbolTable,
    pub(super) locals: BTreeMap<String, LocalBinding>,
    pub(super) moved_ids: BTreeSet<u64>,
    pub(super) next_binding_id: u64,
    pub(super) diags: &'a mut Vec<Diagnostic>,
    pub(super) in_ensures: bool,
    pub(super) in_contract: bool,
    pub(super) depth: usize,
    /// Each enclosing loop; `must` bindings at or above its watermark are loop-local.
    pub(super) loop_stack: Vec<loops::LoopFrame>,
    /// Set when the last checked expression diverged on every path (type `Never`).
    pub(super) diverged_expr: bool,
}

impl<'a> FnChecker<'a> {
    fn push(&mut self, span: Span, message: impl Into<String>, suggestion: Option<String>) {
        self.diags.push(diag(self.symbol, span, message, suggestion));
    }
}

fn check_fn(f: &FnDecl, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    check_sig(&f.sig.name, &f.sig, table, diags);
    let mut locals = BTreeMap::new();
    let mut next_binding_id = 0_u64;
    for p in &f.sig.params {
        locals.insert(
            p.name.clone(),
            LocalBinding {
                id: next_binding_id,
                ty: p.ty.clone(),
                mutable: matches!(p.mode, ParamMode::Edit | ParamMode::Take),
                is_must: table.is_must_type(&p.ty) && p.mode == ParamMode::Take,
                span: p.span,
            },
        );
        next_binding_id += 1;
    }

    let mut checker: FnChecker<'_> = FnChecker {
        symbol: &f.sig.name,
        sig: &f.sig,
        table,
        locals,
        moved_ids: BTreeSet::new(),
        next_binding_id,
        diags,
        in_ensures: false,
        in_contract: false,
        depth: 0,
        loop_stack: Vec::new(),
        diverged_expr: false,
    };

    // Check contracts (`requires` / `ensures`) on an immutable snapshot of locals
    checker.in_contract = true;
    let contract_locals = checker.locals.clone();
    for clause in &f.contracts {
        checker.locals = contract_locals.clone();
        checker.moved_ids.clear();
        match clause {
            ContractClause::Requires(expr, span) => {
                checker.in_ensures = false;
                if let Some(ty) = checker.check_expr(expr)
                    && ty != TypeExpr::named("Bool")
                {
                    checker.push(
                        *span,
                        format!("`requires` clause must evaluate to `Bool`, got `{ty}`"),
                        None,
                    );
                }
            }
            ContractClause::Ensures(expr, span) => {
                checker.in_ensures = true;
                let res_id = checker.next_binding_id;
                checker.next_binding_id += 1;
                checker.locals.insert(
                    "result".to_string(),
                    LocalBinding {
                        id: res_id,
                        ty: f.sig.ret.clone(),
                        mutable: false,
                        is_must: false,
                        span: *span,
                    },
                );
                if let Some(ty) = checker.check_expr(expr)
                    && ty != TypeExpr::named("Bool")
                {
                    checker.push(
                        *span,
                        format!("`ensures` clause must evaluate to `Bool`, got `{ty}`"),
                        None,
                    );
                }
                checker.in_ensures = false;
            }
        }
    }
    checker.locals = contract_locals;
    checker.moved_ids.clear();
    checker.in_contract = false;

    // Check body statements
    let returned = checker.check_stmts(&f.body);
    if !returned {
        checker.check_no_unconsumed_must(f.sig.span);
        if !table.types_equal(&f.sig.ret, &TypeExpr::unit()) {
            checker.push(
                f.sig.span,
                format!(
                    "function `{}` returns `{}` but not all control-flow paths return a value",
                    f.sig.name, f.sig.ret
                ),
                Some("add a `return` statement on all control-flow paths".to_string()),
            );
        }
    }
}

fn diag(
    symbol: &str,
    span: Span,
    message: impl Into<String>,
    suggestion: Option<String>,
) -> Diagnostic {
    Diagnostic {
        symbol: symbol.to_string(),
        line: span.line,
        col: span.col,
        message: message.into(),
        suggestion,
    }
}

pub fn effects_from(names: &[&str]) -> EffectSet {
    EffectSet {
        effects: names.iter().map(|s| (*s).to_string()).collect(),
    }
}
