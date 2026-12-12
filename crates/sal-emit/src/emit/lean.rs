//! Lean 4 (v4.36) extraction over `FIR`: `sal emit lean` writes one self-contained `.lean` file
//! — the proved `SalRt` prelude, the module's types and functions as total Lean definitions,
//! and every proof obligation as a kernel-checked theorem (see [`lean_thm`]).
//!
//! Functions are `def f .. : Except SalRt.SalFault T` built from `SalRt.bind` (never `do`,
//! `pure`, `partial`, `unsafe`); contract clauses are `def f.requires_<i>` /
//! `def f.ensures_<i>` returning `Except SalRt.SalFault Bool`, and a `law` `L` becomes
//! `def L.requires_<i>` / `def L.ensures_<i>` over the law's parameters. The output never
//! contains `sorry`, `native_decide` or `bv_decide`.

#![forbid(unsafe_code)]

#[path = "lean_expr.rs"]
mod lean_expr;

#[path = "lean_names.rs"]
mod lean_names;

#[path = "lean_ops.rs"]
mod lean_ops;

#[path = "lean_thm.rs"]
mod lean_thm;

#[path = "lean_types.rs"]
mod lean_types;

use super::EmitError;
use lean_expr::{LEAN_M, LeanExprCx, lean_callees, lean_indent, lean_is_eq_helper, lean_monadic};
use lean_names::{LeanVars, lean_bind_param, lean_decl_name};
use lean_types::lean_type;
use sal_core::ast::Module;
use sal_mir::fir::{FirBind, FirClause, FirExpr, FirFn, FirLaw, FirModule, FirType, lower_module_to_fir};
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Target name in diagnostics.
pub const TARGET: &str = "lean";

/// Options of [`emit_lean`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LeanEmitOptions {
    /// Lean namespace of the module (default `SalExtract`).
    pub namespace: String,
    /// Source file named in the header comment.
    pub source: String,
    /// Emit every automatic obligation as an unproved `def .._obligation : Prop`.
    pub allow_unproved: bool,
    /// Append `#print axioms` for every theorem (what `sal emit lean --prove` checks).
    pub axiom_check: bool,
    /// Unique token `#print`ed right before the `#print axioms` block, so `--prove` reads only
    /// the real axiom reports (characters outside `[A-Za-z0-9_]` are dropped; empty prints none).
    pub axiom_marker: String,
}

/// A generated Lean file and its obligations.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LeanEmitted {
    /// The `.lean` source.
    pub source: String,
    /// Theorems (relative to the namespace), in file order.
    pub theorems: Vec<String>,
    /// Unproved obligation definitions (relative to the namespace).
    pub obligations: Vec<String>,
}

/// The `SalRt` prelude parts (byte-identical copies of `proofs/SAL/Extract/Rt/*.lean`, enforced
/// by `tests/lean_rt_embed.rs`), in import (inlining) order.
const LEAN_RT_PARTS: [&str; 7] = [
    include_str!("rt/lean_rt_core.lean"),
    include_str!("rt/lean_rt_seq.lean"),
    include_str!("rt/lean_rt_signed.lean"),
    include_str!("rt/lean_rt_unsigned.lean"),
    include_str!("rt/lean_rt_cast_signed.lean"),
    include_str!("rt/lean_rt_cast_unsigned.lean"),
    include_str!("rt/lean_rt_tactic.lean"),
];

/// Appends the inlined prelude (`import` lines dropped, so the file checks with bare `lean`).
fn lean_rt_prelude(out: &mut String) {
    for part in LEAN_RT_PARTS {
        for line in part.lines().filter(|l| !l.starts_with("import ")) {
            out.push_str(line);
            out.push('\n');
        }
        out.push('\n');
    }
}

// @sace-calls lean_rt_prelude
/// The inlined `SalRt` prelude every extraction starts with (the proof cache binds its hash).
#[must_use]
pub fn lean_rt_prelude_text() -> String {
    let mut out = String::new();
    lean_rt_prelude(&mut out);
    out
}

/// `s` as single-line comment text: line breaks and every other control or non-space whitespace
/// character become `?`, so a crafted source path can never end the `--` comment and inject Lean.
fn lean_comment_text(s: &str) -> String {
    s.chars().map(|c| if c == ' ' || !(c.is_control() || c.is_whitespace()) { c } else { '?' }).collect()
}

pub(super) fn lean_unsupported(construct: impl Into<String>) -> EmitError {
    EmitError::Unsupported { target: TARGET, construct: construct.into() }
}

/// Lowers `module` (tree-shaken to `entries` when given) to `FIR` and emits it as Lean.
///
/// # Errors
/// [`EmitError::Unsupported`] for anything `FIR` v1 or the Lean extraction cannot represent.
pub fn emit_lean_from_module(module: &Module, entries: Option<&[&str]>, opts: &LeanEmitOptions) -> Result<LeanEmitted, EmitError> {
    let fir = lower_module_to_fir(module, entries).map_err(|e| lean_unsupported(e.to_string()))?;
    emit_lean(&fir, opts)
}

/// Emits `fir` as one self-contained Lean 4 file.
///
/// # Errors
/// [`EmitError::Unsupported`] for recursion, recursive types, names that shadow Lean core
/// types, and `ensures` clauses over `edit` parameters.
// @sace-calls lean_comment_text
// @sace-calls lean_decl_name
// @sace-calls lean_fn_defs
// @sace-calls lean_fn_order
// @sace-calls lean_law_defs
// @sace-calls lean_obligations
// @sace-calls lean_rt_prelude
// @sace-calls lean_type_decls
pub fn emit_lean(fir: &FirModule, opts: &LeanEmitOptions) -> Result<LeanEmitted, EmitError> {
    let ns = if opts.namespace.is_empty() { "SalExtract".to_string() } else { lean_decl_name(&opts.namespace) };
    let mut out = format!("-- Generated by `sal emit lean` from `{}`. Do not edit.\n\n", lean_comment_text(&opts.source));
    lean_rt_prelude(&mut out);
    out.push_str("set_option autoImplicit false\nset_option linter.unusedVariables false\n");
    out.push_str("set_option linter.unusedSimpArgs false\nset_option maxHeartbeats 1000000\n\n");
    let _ = writeln!(out, "namespace {ns}\n");
    lean_types::lean_type_decls(fir, &mut out)?;
    let fns = lean_fn_order(fir)?;
    for f in &fns {
        lean_fn_defs(fir, f, &mut out)?;
    }
    for law in &fir.laws {
        lean_law_defs(fir, law, &mut out)?;
    }
    let mut emitted = LeanEmitted::default();
    lean_thm::lean_obligations(fir, &fns, opts.allow_unproved, &mut out, &mut emitted)?;
    let _ = writeln!(out, "end {ns}");
    if opts.axiom_check && !emitted.theorems.is_empty() {
        out.push('\n');
        let marker: String = opts.axiom_marker.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
        if !marker.is_empty() {
            let _ = writeln!(out, "#print \"{marker}\"");
        }
        for t in &emitted.theorems {
            let _ = writeln!(out, "#print axioms {ns}.{t}");
        }
    }
    emitted.source = out;
    Ok(emitted)
}

/// Functions in definition order (callees first); recursion is rejected.
// @sace-calls lean_callees
// @sace-calls lean_is_eq_helper
// @sace-calls lean_unsupported
// @sace-calls visit
fn lean_fn_order(fir: &FirModule) -> Result<Vec<&FirFn>, EmitError> {
    // @sace-calls lean_callees
    // @sace-calls lean_is_eq_helper
    // @sace-calls lean_unsupported
    fn visit<'a>(
        fir: &'a FirModule,
        f: &'a FirFn,
        active: &mut BTreeSet<String>,
        done: &mut BTreeSet<String>,
        order: &mut Vec<&'a FirFn>,
    ) -> Result<(), EmitError> {
        if done.contains(&f.name) {
            return Ok(());
        }
        if !active.insert(f.name.clone()) {
            return Err(lean_unsupported(format!("recursive function `{}`", f.name)));
        }
        let mut deps = BTreeSet::new();
        lean_callees(&f.body, &mut deps);
        f.requires.iter().chain(&f.ensures).for_each(|c| lean_callees(&c.body, &mut deps));
        for d in deps.iter().filter(|d| **d != f.name) {
            let g = fir.function(d).ok_or_else(|| lean_unsupported(format!("call to unknown function `{d}`")))?;
            visit(fir, g, active, done, order)?;
        }
        active.remove(&f.name);
        done.insert(f.name.clone());
        order.push(f);
        Ok(())
    }
    let (mut active, mut done, mut order) = (BTreeSet::new(), BTreeSet::new(), Vec::new());
    for f in fir.functions.iter().filter(|f| !lean_is_eq_helper(&f.name)) {
        visit(fir, f, &mut active, &mut done, &mut order)?;
    }
    Ok(order)
}

/// `def name (p : T) .. : Except SalRt.SalFault ret :=` + body.
// @sace-calls lean_bind_param
// @sace-calls lean_indent
// @sace-calls lean_monadic
// @sace-calls lean_type
fn lean_def(fir: &FirModule, name: &str, params: &[FirBind], ret: &FirType, body: &FirExpr, out: &mut String) -> Result<(), EmitError> {
    let mut cx = LeanExprCx { fir, vars: LeanVars::default() };
    let mut head = format!("def {name}");
    for p in params {
        let n = lean_bind_param(&mut cx.vars, p);
        let _ = write!(head, " ({n} : {})", lean_type(fir, &p.ty)?);
    }
    let body = lean_monadic(&mut cx, body)?;
    let _ = writeln!(out, "{head} : {LEAN_M} {} :=\n  {}\n", lean_type(fir, ret)?, lean_indent(&body, 2));
    Ok(())
}

/// Contract clause `kind_<index>` of `owner`.
fn lean_clause_def(fir: &FirModule, owner: &str, kind: &str, c: &FirClause, out: &mut String) -> Result<(), EmitError> {
    lean_def(fir, &format!("{owner}.{kind}_{}", c.index), &c.params, &FirType::Bool, &c.body, out)
}

/// Function `f` (its result type extended by its `edit` parameters) and its contract clauses.
// @sace-calls lean_clause_def
// @sace-calls lean_decl_name
// @sace-calls lean_def
fn lean_fn_defs(fir: &FirModule, f: &FirFn, out: &mut String) -> Result<(), EmitError> {
    let name = lean_decl_name(&f.name);
    let _ = writeln!(out, "-- source: fn `{}`", f.name);
    for c in &f.requires {
        lean_clause_def(fir, &name, "requires", c, out)?;
    }
    let edits: Vec<FirType> = f.params.iter().filter(|p| p.edit).map(|p| p.bind.ty.clone()).collect();
    let ret = if edits.is_empty() { f.ret.clone() } else { FirType::Tuple([vec![f.ret.clone()], edits].concat()) };
    let params: Vec<FirBind> = f.params.iter().map(|p| p.bind.clone()).collect();
    lean_def(fir, &name, &params, &ret, &f.body, out)?;
    for c in &f.ensures {
        lean_clause_def(fir, &name, "ensures", c, out)?;
    }
    Ok(())
}

/// The clauses of `law` as definitions over its parameters.
// @sace-calls lean_clause_def
// @sace-calls lean_decl_name
fn lean_law_defs(fir: &FirModule, law: &FirLaw, out: &mut String) -> Result<(), EmitError> {
    let name = lean_decl_name(&law.name);
    let _ = writeln!(out, "-- source: law `{}`", law.name);
    for c in &law.requires {
        lean_clause_def(fir, &name, "requires", c, out)?;
    }
    for c in &law.ensures {
        lean_clause_def(fir, &name, "ensures", c, out)?;
    }
    Ok(())
}
