//! Lean 4 identifiers for `sal emit lean`: reserved-word escaping with `«»`, qualified names,
//! and the per-function variable naming (parameters keep their SAL names, locals are `v<n>`,
//! emitter temporaries are `w<n>`, so the three never collide).

#![forbid(unsafe_code)]

use sal_mir::fir::{FirBind, FirType, FirVar};
use std::collections::{BTreeMap, BTreeSet};

/// Lean 4 keywords and core names a SAL identifier must not shadow verbatim.
const LEAN_RESERVED: &[&str] = &[
    "at", "by", "calc", "class", "def", "deriving", "do", "else", "end", "example", "exists", "export",
    "extends", "false", "for", "forall", "from", "fun", "have", "if", "import", "in", "inductive", "infix",
    "infixl", "infixr", "instance", "lemma", "let", "local", "macro", "match", "mut", "mutual", "namespace",
    "notation", "noncomputable", "open", "partial", "postfix", "prefix", "private", "Prop", "protected",
    "return", "section", "show", "Sort", "sorry", "structure", "suffices", "syntax", "then", "theorem", "true",
    "try", "Type", "universe", "unless", "unsafe", "variable", "where", "with", "mk", "default", "decide",
];

/// `true` for a plain Lean identifier component that needs no escaping.
fn lean_plain_ident(raw: &str) -> bool {
    let mut chars = raw.chars();
    let Some(first) = chars.next() else { return false };
    first.is_ascii_alphabetic()
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
        && !LEAN_RESERVED.contains(&raw)
}

/// One identifier component: verbatim when plain, otherwise `«raw»`.
#[must_use]
pub(super) fn lean_ident(raw: &str) -> String {
    if lean_plain_ident(raw) { raw.to_string() } else { format!("«{raw}»") }
}

/// A SAL (possibly `::`-qualified) declaration name as a dotted Lean name.
#[must_use]
pub(super) fn lean_decl_name(raw: &str) -> String {
    raw.split("::").map(lean_ident).collect::<Vec<_>>().join(".")
}

/// Per-function names and types of `FIR` variables.
#[derive(Debug, Default)]
pub(super) struct LeanVars {
    names: BTreeMap<FirVar, String>,
    types: BTreeMap<FirVar, FirType>,
    used: BTreeSet<String>,
    next_temp: u32,
}

/// Binds a parameter under its SAL name (deduplicated; never of the `v<n>` / `w<n>` shape).
pub(super) fn lean_bind_param(vars: &mut LeanVars, b: &FirBind) -> String {
    let base = if b.hint.is_empty() { format!("p{}", b.var.0) } else { b.hint.clone() };
    let reserved_shape = |s: &str| {
        let mut cs = s.chars();
        matches!(cs.next(), Some('v' | 'w')) && !s[1..].is_empty() && s[1..].chars().all(|c| c.is_ascii_digit())
    };
    let mut name = if reserved_shape(&base) { format!("{base}_") } else { base };
    while vars.used.contains(&name) {
        name.push('_');
    }
    let ident = lean_ident(&name);
    vars.used.insert(name);
    vars.names.insert(b.var, ident.clone());
    vars.types.insert(b.var, b.ty.clone());
    ident
}

/// Binds a local as `v<n>`.
pub(super) fn lean_bind_local(vars: &mut LeanVars, b: &FirBind) -> String {
    let name = format!("v{}", b.var.0);
    vars.names.insert(b.var, name.clone());
    vars.types.insert(b.var, b.ty.clone());
    name
}

/// A fresh emitter temporary `w<n>`.
pub(super) fn lean_temp(vars: &mut LeanVars) -> String {
    vars.next_temp += 1;
    format!("w{}", vars.next_temp)
}

/// The Lean name of a bound variable (`v<n>` if it was never bound).
#[must_use]
pub(super) fn lean_var_name(vars: &LeanVars, v: FirVar) -> String {
    vars.names.get(&v).cloned().unwrap_or_else(|| format!("v{}", v.0))
}

/// The `FIR` type of a bound variable.
#[must_use]
pub(super) fn lean_var_type(vars: &LeanVars, v: FirVar) -> Option<&FirType> {
    vars.types.get(&v)
}

#[cfg(test)]
mod tests {
    use super::{lean_decl_name, lean_ident};

    #[test]
    fn reserved_and_odd_identifiers_are_escaped() {
        assert_eq!(lean_ident("rights"), "rights");
        assert_eq!(lean_ident("fun"), "«fun»");
        assert_eq!(lean_ident("__sal_eq_Rights"), "«__sal_eq_Rights»");
        assert_eq!(lean_decl_name("authz::rights::union"), "authz.rights.union");
    }
}
