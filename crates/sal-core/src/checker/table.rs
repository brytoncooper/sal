use super::resolve::{NameIndex, resolve_item};
use super::{CheckError, Diagnostic, diag};
use crate::ast::{
    ChoiceDecl, FnDecl, FnSig, InterfaceDecl, Item, RecordDecl, Span, TypeExpr, UnitDecl,
};
use std::collections::{BTreeMap, BTreeSet};

pub fn unknown_type_diag(symbol: &str, span: Span, label: String, ty: &TypeExpr) -> Diagnostic {
    let hint = SymbolTable::legacy_type_hint(ty);
    let message = match &hint {
        Some(h) => format!("{label} ({h})"),
        None => label,
    };
    diag(symbol, span, message, hint)
}

pub fn is_primitive_numeric_type(ty: &TypeExpr) -> bool {
    matches!(
        ty,
        TypeExpr::Named(n)
            if matches!(
                n.as_str(),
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
            )
    )
}

pub fn contains_secret(table: &SymbolTable, ty: &TypeExpr) -> bool {
    let mut visited = BTreeSet::new();
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            TypeExpr::Named(n) => {
                if !visited.insert(n.as_str()) {
                    continue;
                }
                if let Some(u) = table.units.get(n) {
                    stack.push(&u.base);
                } else if let Some(r) = table.records.get(n) {
                    for f in &r.fields {
                        stack.push(&f.ty);
                    }
                } else if let Some(c) = table.choices.get(n) {
                    for v in &c.variants {
                        for f in &v.fields {
                            stack.push(&f.ty);
                        }
                    }
                }
            }
            TypeExpr::Generic { name, args } => {
                if name == "Secret" {
                    return true;
                }
                for a in args {
                    stack.push(a);
                }
            }
            TypeExpr::Array { elem, .. } => stack.push(elem),
        }
    }
    false
}

#[derive(Debug, Clone, Default)]
pub struct SymbolTable {
    pub units: BTreeMap<String, UnitDecl>,
    pub records: BTreeMap<String, RecordDecl>,
    pub choices: BTreeMap<String, ChoiceDecl>,
    pub interfaces: BTreeMap<String, InterfaceDecl>,
    pub functions: BTreeMap<String, FnSig>,
    pub variants_to_choice: BTreeMap<String, String>,
    /// Namespace and visibility of every declaration, by qualified name.
    pub index: NameIndex,
}

impl SymbolTable {
    pub fn from_items<'a>(items: impl IntoIterator<Item = &'a Item>) -> Result<Self, CheckError> {
        let mut table = Self::default();
        let mut diags = Vec::new();
        let mut tests = BTreeSet::new();
        let items: Vec<&Item> = items.into_iter().collect();
        table.index = NameIndex::from_items(items.iter().copied());
        // Declarations are registered under qualified names; resolution
        // diagnostics are reported when each item itself is checked.
        // @sace-calls resolve_item
        for item in items {
            let (resolved, _) = resolve_item(item, &table.index);
            let item: &Item = &resolved;
            match item {
                Item::Unit(u) => {
                    if table.units.insert(u.name.clone(), u.clone()).is_some() {
                        diags.push(diag(
                            &u.name,
                            u.span,
                            format!("duplicate unit `{}`", u.name),
                            None,
                        ));
                    }
                }
                Item::Record(r) => {
                    if table.records.insert(r.name.clone(), r.clone()).is_some() {
                        diags.push(diag(
                            &r.name,
                            r.span,
                            format!("duplicate record `{}`", r.name),
                            None,
                        ));
                    }
                }
                Item::Choice(c) => {
                    for v in &c.variants {
                        table
                            .variants_to_choice
                            .insert(v.name.clone(), c.name.clone());
                    }
                    if table.choices.insert(c.name.clone(), c.clone()).is_some() {
                        diags.push(diag(
                            &c.name,
                            c.span,
                            format!("duplicate choice `{}`", c.name),
                            None,
                        ));
                    }
                }
                Item::Interface(i) => {
                    if table.interfaces.insert(i.name.clone(), i.clone()).is_some() {
                        diags.push(diag(
                            &i.name,
                            i.span,
                            format!("duplicate interface `{}`", i.name),
                            None,
                        ));
                    }
                }
                Item::Test(t) => {
                    if !tests.insert(t.name.clone()) {
                        diags.push(diag(&t.name, t.span, format!("duplicate test `{}`", t.name), None));
                    }
                }
                Item::Fn(FnDecl { sig, .. }) | Item::ExternFn(sig) => {
                    if table.functions.insert(sig.name.clone(), sig.clone()).is_some() {
                        diags.push(diag(
                            &sig.name,
                            sig.span,
                            format!("duplicate function `{}`", sig.name),
                            None,
                        ));
                    }
                }
            }
        }
        if diags.is_empty() {
            Ok(table)
        } else {
            Err(CheckError { diagnostics: diags })
        }
    }

    pub fn canonical_type_name(name: &str) -> &str {
        match name {
            "Int64" => "Int",
            "Float64" => "Float",
            other => other,
        }
    }

    // @sace-calls is_never
    pub fn types_equal(&self, a: &TypeExpr, b: &TypeExpr) -> bool {
        if super::branch_expr::is_never(a) || super::branch_expr::is_never(b) {
            return true;
        }
        match (a, b) {
            (TypeExpr::Named(na), TypeExpr::Named(nb)) => {
                Self::canonical_type_name(na) == Self::canonical_type_name(nb)
            }
            (
                TypeExpr::Generic { name: na, args: aa },
                TypeExpr::Generic { name: nb, args: ab },
            ) => {
                na == nb
                    && aa.len() == ab.len()
                    && aa.iter().zip(ab.iter()).all(|(x, y)| self.types_equal(x, y))
            }
            (
                TypeExpr::Array { elem: ea, size: sa },
                TypeExpr::Array { elem: eb, size: sb },
            ) => sa == sb && self.types_equal(ea, eb),
            _ => false,
        }
    }

    pub fn legacy_type_hint(ty: &TypeExpr) -> Option<String> {
        match ty {
            TypeExpr::Named(n) => match n.as_str() {
                "I64" => Some("use `Int` (or `Int64`) instead of `I64`".to_string()),
                "F64" => Some("use `Float` (or `Float64`) instead of `F64`".to_string()),
                "I32" => Some("use `Int32` (or `Int`) instead of `I32`".to_string()),
                "U64" => Some("use `UInt64` instead of `U64`".to_string()),
                "U32" => Some("use `UInt32` instead of `U32`".to_string()),
                "F32" => Some("use `Float32` instead of `F32`".to_string()),
                _ => None,
            },
            TypeExpr::Generic { args, .. } => args.iter().find_map(Self::legacy_type_hint),
            TypeExpr::Array { elem, .. } => Self::legacy_type_hint(elem),
        }
    }

    pub fn is_valid_type(&self, ty: &TypeExpr) -> bool {
        match ty {
            TypeExpr::Named(n) => {
                matches!(
                    n.as_str(),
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
                ) || self.units.contains_key(n)
                    || self.records.contains_key(n)
                    || self.choices.contains_key(n)
                    || self.interfaces.contains_key(n)
            }
            TypeExpr::Generic { name, args } => {
                matches!(
                    name.as_str(),
                    "Secret"
                        | "Option"
                        | "Result"
                        | "Pool"
                        | "Id"
                        | "List"
                        | "Map"
                        | "Array"
                        | "Set"
                        | "Queue"
                        | "Bytes"
                ) && args.iter().all(|a| self.is_valid_type(a))
            }
            TypeExpr::Array { elem, size } => *size != 0 && self.is_valid_type(elem),
        }
    }

    pub fn is_must_type(&self, ty: &TypeExpr) -> bool {
        let mut visited = BTreeSet::new();
        let mut stack = vec![ty];
        while let Some(cur) = stack.pop() {
            match cur {
                TypeExpr::Named(n) => {
                    if !visited.insert(n.as_str()) {
                        continue;
                    }
                    if let Some(r) = self.records.get(n) {
                        if r.is_must {
                            return true;
                        }
                        for f in &r.fields {
                            stack.push(&f.ty);
                        }
                    } else if let Some(c) = self.choices.get(n) {
                        for v in &c.variants {
                            for f in &v.fields {
                                stack.push(&f.ty);
                            }
                        }
                    } else if let Some(u) = self.units.get(n) {
                        stack.push(&u.base);
                    }
                }
                TypeExpr::Generic { args, .. } => {
                    for a in args {
                        stack.push(a);
                    }
                }
                TypeExpr::Array { elem, .. } => stack.push(elem),
            }
        }
        false
    }

    pub fn is_numeric_type(&self, ty: &TypeExpr) -> bool {
        let mut visited = BTreeSet::new();
        let mut cur = ty;
        loop {
            if is_primitive_numeric_type(cur) {
                return true;
            }
            if let TypeExpr::Named(n) = cur
                && visited.insert(n.as_str())
                && let Some(u) = self.units.get(n)
            {
                cur = &u.base;
                continue;
            }
            return false;
        }
    }
}
