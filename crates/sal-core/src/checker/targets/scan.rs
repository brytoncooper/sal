//! Direct (non-transitive) facts for one symbol, plus its outgoing dependency edges.

use super::{
    CapabilityTier, DEVICE, EMITTED, SymbolTargetReport, TargetCompat, TargetId,
    TargetIncompatibilityReason as Why,
};
use crate::ast::{
    ChoiceDecl, Expr, FnSig, MatchArm, ParamMode, Pattern, Stmt, TypeExpr,
};
use crate::builtins::lookup_builtin;
use crate::checker::SymbolTable;
use crate::contract::ResourceFacts;
use std::collections::{BTreeMap, BTreeSet};

/// `(namespace, name)`.
pub(super) type Key = (&'static str, String);

#[derive(Debug, Clone, Default)]
pub(super) struct Node {
    pub(super) facts: ResourceFacts,
    reasons: BTreeMap<TargetId, BTreeSet<Why>>,
    pub(super) types: BTreeSet<String>,
    pub(super) calls: BTreeSet<String>,
}

impl Node {
    pub(super) fn reject(&mut self, targets: &[TargetId], reason: &Why) {
        for &target in targets {
            self.reasons.entry(target).or_default().insert(reason.clone());
        }
    }

    fn raise(&mut self, tier: CapabilityTier) {
        self.facts.capability_tier = self.facts.capability_tier.max(tier);
    }

    // @sace-calls reject
    // @sace-calls raise
    // @sace-calls use_named_type
    pub(super) fn use_type(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Named(name) => self.use_named_type(name),
            TypeExpr::Array { elem, size } => {
                // WGSL has no zero-length `array<T, 0>`.
                if *size == 0 {
                    self.reject(&[TargetId::Wgsl], &Why::UsesFixedArray);
                }
                self.use_type(elem);
            }
            TypeExpr::Generic { name, args } => {
                let heap = matches!(name.as_str(), "List" | "Map" | "Set" | "Queue" | "Pool");
                let reason = if heap {
                    self.raise(CapabilityTier::Alloc);
                    Why::UsesHeapType(name.clone())
                } else {
                    Why::UsesGenericType(name.clone())
                };
                if matches!(name.as_str(), "Option" | "Result") {
                    self.reject(&TargetId::ALL, &reason);
                } else {
                    self.reject(EMITTED, &reason);
                    // WASM peels `Secret<T>` to `T`.
                    if name != "Secret" {
                        self.reject(&[TargetId::Wasm], &reason);
                    }
                }
                for arg in args {
                    self.use_type(arg);
                }
            }
        }
    }

    // @sace-calls reject
    // @sace-calls raise
    fn use_named_type(&mut self, name: &str) {
        use TargetId::{C11, Js, St, Wasm, Wgsl};
        match name {
            "Bool" | "Unit" | "Float32" | "Int32" | "UInt32" => {}
            "Int8" | "Int16" | "UInt8" | "UInt16" => {
                self.reject(&[Wgsl], &Why::UsesNarrowScalar(name.to_string()));
            }
            "Int" | "Int64" | "UInt64" | "Float" | "Float64" => {
                self.raise(CapabilityTier::Core64);
                self.reject(&[Wgsl], &Why::Uses64BitScalar(name.to_string()));
            }
            "Decimal" => {
                self.facts.uses_decimal = true;
                self.raise(CapabilityTier::Core64);
                self.reject(DEVICE, &Why::UsesDecimal);
            }
            "String" => {
                self.raise(CapabilityTier::Alloc);
                self.reject(&[Wasm, Wgsl, St], &Why::UsesHeapType(name.to_string()));
            }
            "Bytes" => {
                self.raise(CapabilityTier::Alloc);
                self.reject(&[Wasm, C11, Js, Wgsl, St], &Why::UsesHeapType(name.to_string()));
            }
            user => {
                self.types.insert(user.to_string());
            }
        }
    }

    // @sace-calls reject
    // @sace-calls raise
    fn use_effect(&mut self, effect: &str) {
        let hosted = matches!(effect, "alloc" | "io" | "net" | "log");
        if hosted {
            self.raise(CapabilityTier::Alloc);
        }
        let targets = if hosted || effect == "ffi" { DEVICE } else { &[TargetId::Wgsl][..] };
        self.reject(targets, &Why::UsesEffect(effect.to_string()));
        self.facts.may_alloc |= effect == "alloc";
        self.facts.may_suspend |= matches!(effect, "io" | "net");
        self.facts.uses_ffi |= effect == "ffi";
    }

    // @sace-calls reject
    // @sace-calls use_type
    // @sace-calls use_effect
    // @sace-calls use_edit_param
    pub(super) fn use_sig(&mut self, sig: &FnSig, table: &SymbolTable) {
        for effect in &sig.effects.effects {
            self.use_effect(effect);
        }
        for param in &sig.params {
            self.use_type(&param.ty);
            if param.mode == ParamMode::Edit {
                self.use_edit_param(&param.ty, table);
            }
        }
        self.use_type(&sig.ret);
        if matches!(sig.ret, TypeExpr::Array { .. }) {
            self.reject(&[TargetId::C11], &Why::UsesFixedArray);
        }
    }

    // @sace-calls reject
    /// Kotlin passes only records by reference; JS also passes choices.
    fn use_edit_param(&mut self, ty: &TypeExpr, table: &SymbolTable) {
        let name = match ty {
            TypeExpr::Named(name) => name.as_str(),
            TypeExpr::Generic { .. } | TypeExpr::Array { .. } => "",
        };
        if table.records.contains_key(name) {
            return;
        }
        self.reject(&[TargetId::Kotlin], &Why::UsesScalarEdit);
        if !table.choices.contains_key(name) {
            self.reject(&[TargetId::Js], &Why::UsesScalarEdit);
        }
    }

    // @sace-calls reject
    // @sace-calls use_type
    pub(super) fn use_choice(&mut self, choice: &ChoiceDecl) {
        self.reject(&[TargetId::Wgsl], &Why::UsesChoiceOrMatch);
        if choice.variants.iter().any(|v| !v.fields.is_empty()) {
            self.reject(DEVICE, &Why::UsesPayloadChoice);
        }
        for field in choice.variants.iter().flat_map(|v| &v.fields) {
            self.use_type(&field.ty);
        }
    }

    fn use_variant(&mut self, name: &str, table: &SymbolTable) {
        if let Some(choice) = table.variants_to_choice.get(name) {
            self.types.insert(choice.clone());
        }
    }

    // @sace-calls reject
    // @sace-calls use_type
    // @sace-calls use_variant
    // @sace-calls use_expr
    // @sace-calls use_match
    pub(super) fn use_stmts(&mut self, stmts: &[Stmt], table: &SymbolTable) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { ty, value, .. } => {
                    if let Some(ty) = ty {
                        self.use_type(ty);
                    }
                    self.use_expr(value, table);
                }
                Stmt::Assign { target, value, .. } => {
                    self.use_expr(target, table);
                    self.use_expr(value, table);
                }
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.use_expr(cond, table);
                    self.use_stmts(then_body, table);
                    self.use_stmts(else_body, table);
                }
                Stmt::While { cond, body, .. } => {
                    self.use_expr(cond, table);
                    self.use_stmts(body, table);
                }
                Stmt::ForRange { start, end, body, .. } => {
                    self.use_expr(start, table);
                    self.use_expr(end, table);
                    self.use_stmts(body, table);
                }
                Stmt::Match { scrutinee, arms, .. } => self.use_match(scrutinee, arms, table),
                Stmt::Return { value: Some(expr), .. } | Stmt::Expr { expr, .. } => {
                    self.use_expr(expr, table);
                }
                Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    // @sace-calls reject
    // @sace-calls use_type
    // @sace-calls use_named_type
    // @sace-calls use_variant
    // @sace-calls use_call
    // @sace-calls use_match
    pub(super) fn use_expr(&mut self, expr: &Expr, table: &SymbolTable) {
        match expr {
            Expr::IntLit(n, _) if !(i128::from(i32::MIN)..=i128::from(u32::MAX)).contains(n) => {
                self.use_named_type("Int");
            }
            Expr::FloatLit(v, _, _) if !v.is_finite() || v.abs() > f64::from(f32::MAX) => {
                self.use_named_type("Float");
            }
            Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) => {}
            Expr::StrLit(..) => self.use_named_type("String"),
            Expr::Var(name, _) => self.use_variant(name, table),
            Expr::UnitWrap { expr, unit, .. } => {
                self.types.insert(unit.clone());
                self.use_expr(expr, table);
            }
            Expr::Cast { expr, ty, .. } => {
                self.use_type(ty);
                self.use_expr(expr, table);
            }
            Expr::Unary { expr: inner, .. } if matches!(inner.as_ref(), Expr::IntLit(..)) => {
                match expr.integer_literal() {
                    Some(n) if (i128::from(i32::MIN)..=i128::from(i32::MAX)).contains(&n) => {}
                    Some(_) => self.use_named_type("Int"),
                    None => self.use_expr(inner, table),
                }
            }
            Expr::Unary { expr, .. }
            | Expr::Old { expr, .. }
            | Expr::FieldAccess { base: expr, .. } => self.use_expr(expr, table),
            Expr::Try { expr, .. } => {
                self.reject(&TargetId::ALL, &Why::UsesGenericType("Result".to_string()));
                self.use_expr(expr, table);
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.use_expr(lhs, table);
                self.use_expr(rhs, table);
            }
            Expr::Call { callee, args, .. } => {
                self.use_call(callee, table);
                for arg in args {
                    self.use_expr(&arg.expr, table);
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.reject(&TargetId::ALL, &Why::UsesInterface);
                self.use_expr(receiver, table);
                for arg in args {
                    self.use_expr(&arg.expr, table);
                }
            }
            Expr::If { cond, then_body, else_body, .. } => {
                self.use_expr(cond, table);
                self.use_stmts(then_body, table);
                self.use_stmts(else_body, table);
            }
            Expr::ArrayLit { elements, .. } => {
                elements.iter().for_each(|e| self.use_expr(e, table));
            }
            Expr::Match { scrutinee, arms, .. } => self.use_match(scrutinee, arms, table),
        }
    }

    // @sace-calls reject
    // @sace-calls use_expr
    // @sace-calls use_variant
    // @sace-calls use_stmts
    /// Statement and expression `match`: WGSL lowers neither.
    fn use_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], table: &SymbolTable) {
        self.reject(&[TargetId::Wgsl], &Why::UsesChoiceOrMatch);
        self.use_expr(scrutinee, table);
        for arm in arms {
            if let Pattern::Variant { name, .. } = &arm.pattern {
                self.use_variant(name, table);
            }
            self.use_stmts(&arm.body, table);
        }
    }

    // @sace-calls reject
    // @sace-calls use_variant
    // @sace-calls use_builtin
    fn use_call(&mut self, callee: &str, table: &SymbolTable) {
        if table.records.contains_key(callee) {
            self.types.insert(callee.to_string());
        } else if table.variants_to_choice.contains_key(callee) {
            self.use_variant(callee, table);
        } else if table.functions.contains_key(callee) {
            self.calls.insert(callee.to_string());
        } else if matches!(callee, "Some" | "None" | "Ok" | "Err") {
            let name = if matches!(callee, "Some" | "None") { "Option" } else { "Result" };
            self.reject(&TargetId::ALL, &Why::UsesGenericType(name.to_string()));
        } else if INTRINSICS.contains(&callee) {
            // Lowered by every backend; operand types are checked via their declarations.
        } else if lookup_builtin(callee).is_some() {
            self.use_builtin(callee);
        } else {
            self.calls.insert(callee.to_string());
        }
    }

    // @sace-calls reject
    // @sace-calls raise
    // @sace-calls use_named_type
    // @sace-calls use_effect
    fn use_builtin(&mut self, name: &str) {
        if let Some(spec) = lookup_builtin(name) {
            for effect in spec.effects {
                self.use_effect(effect);
            }
            if spec.ret == "Decimal" || spec.params.iter().any(|(_, ty)| *ty == "Decimal") {
                self.use_named_type("Decimal");
            } else if ["string", "bytes", "list", "map", "pool"]
                .iter()
                .any(|prefix| name.starts_with(prefix))
            {
                self.raise(CapabilityTier::Alloc);
            }
        }
        let reason = Why::UsesBuiltin(name.to_string());
        for target in TargetId::ALL {
            if !lowers_builtin(target, name) {
                self.reject(&[target], &reason);
            }
        }
    }

    // @sace-calls reject
    // @sace-calls raise
    /// Merge one dependency into this node and report whether anything changed.
    ///
    /// Type dependencies contribute their reasons verbatim; calls contribute `TransitiveCallee`.
    pub(super) fn absorb(&mut self, (namespace, name): &Key, dep: &Self) -> bool {
        let state = |n: &Self| {
            let count: usize = n.reasons.values().map(BTreeSet::len).sum();
            let f = &n.facts;
            (f.capability_tier, f.may_alloc, f.may_suspend, f.uses_decimal, f.uses_ffi, count)
        };
        let before = state(self);
        self.raise(dep.facts.capability_tier);
        self.facts.may_alloc |= dep.facts.may_alloc;
        self.facts.may_suspend |= dep.facts.may_suspend;
        self.facts.uses_decimal |= dep.facts.uses_decimal;
        self.facts.uses_ffi |= dep.facts.uses_ffi;
        for (&target, reasons) in &dep.reasons {
            if *namespace == "type" {
                self.reasons.entry(target).or_default().extend(reasons.iter().cloned());
            } else if !reasons.is_empty() {
                self.reject(&[target], &Why::TransitiveCallee(name.clone()));
            }
        }
        before != state(self)
    }

    pub(super) fn finish(mut self) -> SymbolTargetReport {
        let targets: BTreeMap<TargetId, TargetCompat> = TargetId::ALL
            .into_iter()
            .map(|target| {
                let compat = match self.reasons.remove(&target) {
                    Some(reasons) if !reasons.is_empty() => {
                        TargetCompat::Incompatible(reasons.into_iter().collect())
                    }
                    _ => TargetCompat::Compatible,
                };
                (target, compat)
            })
            .collect();
        self.facts.compatible_targets = targets
            .iter()
            .filter(|(_, compat)| **compat == TargetCompat::Compatible)
            .map(|(target, _)| *target)
            .collect();
        SymbolTargetReport { facts: self.facts, targets }
    }
}

/// Phase 1.1.1 bit, fixed-array and assertion intrinsics that every backend lowers.
const INTRINSICS: &[&str] =
    &["rotateLeft", "rotateRight", "arrayGet", "arraySet", "arrayLength", "assert", "assertEq"];

/// Whether a backend lowers a runtime builtin.
fn lowers_builtin(target: TargetId, name: &str) -> bool {
    let decimal = name.starts_with("decimal");
    let text = matches!(
        name,
        "stringLength" | "stringEquals" | "stringConcat" | "bytesLength" | "bytesGet"
    );
    match target {
        TargetId::Native => true,
        TargetId::Wasm | TargetId::C11 | TargetId::Rust => decimal,
        TargetId::Swift | TargetId::Kotlin => decimal || text,
        TargetId::Js | TargetId::Wgsl | TargetId::St => false,
    }
}
