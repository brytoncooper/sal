use crate::ast::{ContractClause, Expr, Item, Module, Stmt, TypeExpr};
use crate::checker::targets::{CapabilityTier, TargetCompat, TargetId, analyze_module_targets};
use crate::parser::{format_expr, format_fn_sig};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum SymbolRefKind {
    Calls,
    TypeRef,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct SymbolRef {
    pub name: String,
    pub kind: SymbolRefKind,
}

/// Derived resource and portability facts for a symbol and its dependency closure.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
#[allow(clippy::struct_excessive_bools)] // Independent wire-format facts, not a state machine.
pub struct ResourceFacts {
    pub may_alloc: bool,
    /// Declares an `io` or `net` effect, so a call may block or suspend.
    pub may_suspend: bool,
    pub uses_decimal: bool,
    pub uses_ffi: bool,
    /// Participates in a direct or mutual call cycle.
    pub is_recursive: bool,
    pub capability_tier: CapabilityTier,
    /// Targets that can compile the symbol, in canonical [`TargetId`] order.
    pub compatible_targets: Vec<TargetId>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolContract {
    pub surface: String,
    pub hash: String,
    /// Derived from the dependency closure; never part of `hash`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resource_facts: Option<ResourceFacts>,
    /// Per-target verdicts with reason codes; never part of `hash`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub target_compat: BTreeMap<TargetId, TargetCompat>,
    /// Reserved for Phase 4 optimization dependencies (inlining, regions, specialization).
    /// Never part of `hash`, so an optimization-only change keeps the semantic contract.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub opt_deps: Vec<String>,
}

/// Extract the canonical signature/contract of a SAL symbol (strictly excluding function body).
pub fn extract_contract(item: &Item) -> SymbolContract {
    let surface = match item {
        Item::Unit(u) => format!("unit {}:{}", u.name, u.base),
        Item::Record(r) => {
            let k = if r.is_must { "must record" } else { "record" };
            let fields: Vec<String> = r
                .fields
                .iter()
                .map(|f| format!("{}:{}", f.name, f.ty))
                .collect();
            format!("{k} {}({})", r.name, fields.join(","))
        }
        Item::Choice(c) => {
            let variants: Vec<String> = c
                .variants
                .iter()
                .map(|v| {
                    let fs: Vec<String> = v
                        .fields
                        .iter()
                        .map(|f| format!("{}:{}", f.name, f.ty))
                        .collect();
                    format!("{}({})", v.name, fs.join(","))
                })
                .collect();
            format!("choice {}[{}]", c.name, variants.join("|"))
        }
        Item::Interface(i) => {
            let ms: Vec<String> = i.methods.iter().map(format_fn_sig).collect();
            format!("interface {}[{}]", i.name, ms.join(";"))
        }
        Item::Fn(f) => {
            let mut s = format_fn_sig(&f.sig);
            for clause in &f.contracts {
                match clause {
                    ContractClause::Requires(e, _) => {
                        s.push_str(" requires ");
                        s.push_str(&format_expr(e));
                    }
                    ContractClause::Ensures(e, _) => {
                        s.push_str(" ensures ");
                        s.push_str(&format_expr(e));
                    }
                }
            }
            s
        }
        Item::ExternFn(sig) => format!("extern {}", format_fn_sig(sig)),
    };
    let digest = Sha256::digest(format!("sal\0{surface}").as_bytes());
    let mut hash = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(hash, "{b:02x}");
    }
    SymbolContract {
        surface,
        hash,
        resource_facts: None,
        target_compat: BTreeMap::new(),
        opt_deps: Vec::new(),
    }
}

/// Extract contracts for every item of `module`, in item order, with derived resource facts.
///
/// `surface` and `hash` are identical to [`extract_contract`] for the same item.
#[must_use]
pub fn extract_module_contracts(module: &Module) -> Vec<SymbolContract> {
    let report = analyze_module_targets(module);
    module
        .items
        .iter()
        .map(|item| {
            let mut contract = extract_contract(item);
            if let Some(symbol) = report.for_item(item) {
                contract.resource_facts = Some(symbol.facts.clone());
                contract.target_compat.clone_from(&symbol.targets);
            }
            contract
        })
        .collect()
}

/// Extract every outgoing symbol reference from a SAL symbol.
pub fn extract_refs(item: &Item) -> BTreeSet<SymbolRef> {
    let mut refs = BTreeSet::new();
    match item {
        Item::Unit(u) => collect_type_refs(&u.base, &mut refs),
        Item::Record(r) => {
            for f in &r.fields {
                collect_type_refs(&f.ty, &mut refs);
            }
        }
        Item::Choice(c) => {
            for v in &c.variants {
                for f in &v.fields {
                    collect_type_refs(&f.ty, &mut refs);
                }
            }
        }
        Item::Interface(i) => {
            for m in &i.methods {
                for p in &m.params {
                    collect_type_refs(&p.ty, &mut refs);
                }
                collect_type_refs(&m.ret, &mut refs);
            }
        }
        Item::Fn(f) => {
            for p in &f.sig.params {
                collect_type_refs(&p.ty, &mut refs);
            }
            collect_type_refs(&f.sig.ret, &mut refs);
            for c in &f.contracts {
                match c {
                    ContractClause::Requires(e, _) | ContractClause::Ensures(e, _) => {
                        collect_expr_refs(e, &mut refs);
                    }
                }
            }
            for s in &f.body {
                collect_stmt_refs(s, &mut refs);
            }
        }
        Item::ExternFn(sig) => {
            for p in &sig.params {
                collect_type_refs(&p.ty, &mut refs);
            }
            collect_type_refs(&sig.ret, &mut refs);
        }
    }
    refs.retain(|r| r.name != item.name());
    refs
}

fn is_builtin_type(name: &str) -> bool {
    matches!(
        name,
        "Int"
            | "Int8"
            | "Int16"
            | "Int32"
            | "Int64"
            | "UInt8"
            | "UInt16"
            | "UInt32"
            | "UInt64"
            | "Float"
            | "Float32"
            | "Float64"
            | "Decimal"
            | "Bool"
            | "Unit"
            | "String"
            | "Bytes"
            | "Secret"
            | "Option"
            | "Result"
            | "Pool"
            | "Id"
            | "List"
            | "Map"
            | "Array"
            | "Set"
            | "Queue"
    )
}

fn collect_type_refs(ty: &TypeExpr, out: &mut BTreeSet<SymbolRef>) {
    match ty {
        TypeExpr::Named(n) => {
            if !is_builtin_type(n) {
                out.insert(SymbolRef {
                    name: n.clone(),
                    kind: SymbolRefKind::TypeRef,
                });
            }
        }
        TypeExpr::Generic { name, args } => {
            if !is_builtin_type(name) {
                out.insert(SymbolRef {
                    name: name.clone(),
                    kind: SymbolRefKind::TypeRef,
                });
            }
            for a in args {
                collect_type_refs(a, out);
            }
        }
        TypeExpr::Array { elem, .. } => collect_type_refs(elem, out),
    }
}

fn collect_stmt_refs(stmt: &Stmt, out: &mut BTreeSet<SymbolRef>) {
    match stmt {
        Stmt::Let { ty, value, .. } => {
            if let Some(t) = ty {
                collect_type_refs(t, out);
            }
            collect_expr_refs(value, out);
        }
        Stmt::Assign { target, value, .. } => {
            collect_expr_refs(target, out);
            collect_expr_refs(value, out);
        }
        Stmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            collect_expr_refs(cond, out);
            for s in then_body {
                collect_stmt_refs(s, out);
            }
            for s in else_body {
                collect_stmt_refs(s, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_expr_refs(cond, out);
            for s in body {
                collect_stmt_refs(s, out);
            }
        }
        Stmt::Match {
            scrutinee, arms, ..
        } => {
            collect_expr_refs(scrutinee, out);
            for arm in arms {
                for s in &arm.body {
                    collect_stmt_refs(s, out);
                }
            }
        }
        Stmt::Return { value, .. } => {
            if let Some(e) = value {
                collect_expr_refs(e, out);
            }
        }
        Stmt::Expr { expr, .. } => collect_expr_refs(expr, out),
    }
}

fn collect_expr_refs(expr: &Expr, out: &mut BTreeSet<SymbolRef>) {
    match expr {
        Expr::IntLit(_, _)
        | Expr::FloatLit(_, _, _)
        | Expr::BoolLit(_, _)
        | Expr::StrLit(_, _) => {}
        Expr::Var(_, _) => {}
        Expr::UnitWrap { expr, unit, .. } => {
            collect_expr_refs(expr, out);
            out.insert(SymbolRef {
                name: unit.clone(),
                kind: SymbolRefKind::TypeRef,
            });
        }
        Expr::Cast { expr, ty, .. } => {
            collect_expr_refs(expr, out);
            collect_type_refs(ty, out);
        }
        Expr::Unary { expr, .. } | Expr::Old { expr, .. } | Expr::Try { expr, .. } => {
            collect_expr_refs(expr, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_refs(lhs, out);
            collect_expr_refs(rhs, out);
        }
        Expr::FieldAccess { base, .. } => collect_expr_refs(base, out),
        Expr::Call { callee, args, .. } => {
            let kind = if callee
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_uppercase())
            {
                SymbolRefKind::TypeRef
            } else {
                SymbolRefKind::Calls
            };
            out.insert(SymbolRef {
                name: callee.clone(),
                kind,
            });
            for a in args {
                collect_expr_refs(&a.expr, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_refs(receiver, out);
            for a in args {
                collect_expr_refs(&a.expr, out);
            }
        }
    }
}
