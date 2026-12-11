//! Checked AST → `SAL-MIR` lowering: module collection, layouts, entry reachability,
//! statements, unique local naming, and explicit `requires` / `ensures` / `old(...)` traps.

use super::opt::block_terminates;
use super::refs::{TypeRefs, block_uses_decimal};
use super::{
    MirChoice, MirDecFrame, MirError, MirExpr, MirExprKind, MirExtern, MirField, MirFunction,
    MirModule, MirParam, MirRecord, MirStmt, MirType, MirVariant, TRAP_CONTRACT,
};
use crate::jit::contracts::collect_old_exprs;
use crate::jit::dec_scope::module_uses_decimal;
use crate::jit::layout::build_aggregate_layouts;
use crate::jit::unwrap_unit_type;
use sal_core::ast::{
    ChoiceDecl, ContractClause, Expr, FnDecl, FnSig, Item, Module, ParamMode, RecordDecl, TypeExpr,
    UnaryOp,
};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

/// Module-wide symbol tables shared by every function lowering.
pub(super) struct ModuleCtx<'a> {
    pub tys: MirModule,
    pub variants: BTreeMap<String, (String, usize)>,
    pub fns: BTreeMap<&'a str, &'a FnDecl>,
    pub externs: BTreeMap<&'a str, &'a FnSig>,
    units: BTreeMap<String, TypeExpr>,
    record_decls: BTreeMap<String, RecordDecl>,
    choice_decls: BTreeMap<String, ChoiceDecl>,
    uses_decimal: bool,
}

fn layout_offset(offset: i32, owner: &str) -> Result<u32, MirError> {
    u32::try_from(offset).map_err(|_| MirError::Layout(format!("negative offset in `{owner}`")))
}

impl<'a> ModuleCtx<'a> {
    // @sace-calls relayout
    fn collect(module: &'a Module) -> Result<Self, MirError> {
        let mut ctx = Self {
            tys: MirModule::default(),
            variants: BTreeMap::new(),
            fns: BTreeMap::new(),
            externs: BTreeMap::new(),
            units: BTreeMap::new(),
            record_decls: BTreeMap::new(),
            choice_decls: BTreeMap::new(),
            uses_decimal: module_uses_decimal(module),
        };
        for item in &module.items {
            match item {
                Item::Unit(u) => {
                    ctx.units.insert(u.name.clone(), u.base.clone());
                }
                Item::Record(r) => {
                    ctx.record_decls.insert(r.name.clone(), r.clone());
                }
                Item::Choice(c) => {
                    ctx.choice_decls.insert(c.name.clone(), c.clone());
                }
                Item::Fn(f) => {
                    ctx.fns.insert(f.sig.name.as_str(), f);
                }
                Item::ExternFn(sig) => {
                    ctx.externs.insert(sig.name.as_str(), sig);
                }
                // Tests are run by the test runner; they are never exported functions.
                Item::Interface(_) | Item::Test(_) => {}
            }
        }
        let (rl, cl, variants) =
            build_aggregate_layouts(&ctx.units, &ctx.record_decls, &ctx.choice_decls)
                .map_err(|e| MirError::Layout(e.to_string()))?;
        ctx.variants = variants;
        for (name, decl) in &ctx.record_decls {
            let mut fields = Vec::with_capacity(decl.fields.len());
            for f in &decl.fields {
                let off = rl.get(name).and_then(|l| l.field_offsets.get(&f.name)).map_or(0, |l| l.offset);
                let ty = ctx.resolve(&f.ty);
                fields.push(MirField { name: f.name.clone(), ty, offset: layout_offset(off, name)? });
            }
            let size = rl.get(name).map_or(8, |l| l.size_bytes);
            ctx.tys.records.insert(name.clone(), MirRecord { name: name.clone(), fields, size });
        }
        for (name, layout) in &cl {
            let mut variants = Vec::with_capacity(layout.variants.len());
            let decl = ctx.choice_decls.get(name);
            for (v, vdecl) in layout.variants.iter().zip(decl.iter().flat_map(|d| &d.variants)) {
                let mut fields = Vec::with_capacity(v.fields.len());
                for (f, fdecl) in v.fields.iter().zip(&vdecl.fields) {
                    let ty = ctx.resolve(&fdecl.ty);
                    fields.push(MirField { name: f.name.clone(), ty, offset: layout_offset(f.offset, name)? });
                }
                variants.push(MirVariant { name: v.name.clone(), tag: v.tag, fields });
            }
            let choice = MirChoice { name: name.clone(), variants, size: layout.size_bytes };
            ctx.tys.choices.insert(name.clone(), choice);
        }
        for (name, base) in &ctx.units {
            let ty = ctx.resolve(base);
            ctx.tys.units.insert(name.clone(), ty);
        }
        super::layout::relayout(&mut ctx.tys)?;
        Ok(ctx)
    }

    /// Resolve a source type (through `unit` aliases and `Secret<T>`) to its `SAL-MIR` type.
    pub fn resolve(&self, ty: &TypeExpr) -> MirType {
        match unwrap_unit_type(ty, &self.units) {
            TypeExpr::Named(n) if self.record_decls.contains_key(n) => MirType::Record(n.clone()),
            TypeExpr::Named(n) if self.choice_decls.contains_key(n) => MirType::Choice(n.clone()),
            TypeExpr::Named(n) => IntWidth::from_type_name(n).map_or_else(
                || match n.as_str() {
                    "Float32" => MirType::Float32,
                    "Float" | "Float64" => MirType::Float64,
                    "Bool" => MirType::Bool,
                    "Decimal" => MirType::Decimal,
                    "String" => MirType::String,
                    "Bytes" => MirType::Bytes,
                    "Unit" => MirType::Unit,
                    "StrSlice" => MirType::StrSlice,
                    _ => MirType::Handle,
                },
                MirType::Int,
            ),
            TypeExpr::Generic { name, args } => {
                let mut args: Vec<MirType> = args.iter().map(|a| self.resolve(a)).collect();
                match (name.as_str(), args.len()) {
                    ("Own", 1) => MirType::Own(Box::new(args.remove(0))),
                    ("Slice", 1) => MirType::Slice(Box::new(args.remove(0))),
                    ("List" | "Set" | "Queue" | "Pool" | "Id", 1) | ("Map", 2) => MirType::Container(name.clone(), args),
                    _ => MirType::Handle,
                }
            }
            TypeExpr::Array { elem, size } => MirType::Array(Box::new(self.resolve(elem)), *size),
        }
    }

    /// `true` if `ty` mentions `Decimal` (`opaque = false`) or hides one inside an opaque
    /// runtime handle such as `List<Decimal>` (`opaque = true`).
    fn mentions_decimal(&self, ty: &TypeExpr, opaque: bool, seen: &mut BTreeSet<String>) -> bool {
        match unwrap_unit_type(ty, &self.units) {
            TypeExpr::Named(n) if n == "Decimal" => !opaque,
            TypeExpr::Named(n) => {
                if !seen.insert(n.clone()) {
                    return false;
                }
                let record_fields = self.record_decls.get(n).into_iter().flat_map(|r| &r.fields);
                let choice_fields = self.choice_decls.get(n).into_iter().flat_map(|c| &c.variants).flat_map(|v| &v.fields);
                let tys: Vec<&TypeExpr> = record_fields.chain(choice_fields).map(|f| &f.ty).collect();
                tys.into_iter().any(|t| self.mentions_decimal(t, opaque, seen))
            }
            TypeExpr::Generic { name, args } => {
                let inner = opaque && name == "Secret";
                args.iter().any(|a| self.mentions_decimal(a, inner, seen))
            }
            // Arrays are inline values (not opaque handles): their decimals are kept per frame.
            TypeExpr::Array { elem, .. } => self.mentions_decimal(elem, opaque, seen),
        }
    }

    fn mir_params(&self, sig: &FnSig) -> Vec<MirParam> {
        let to_param = |p: &sal_core::ast::Param| MirParam { name: p.name.clone(), ty: self.resolve(&p.ty), mode: p.mode };
        sig.params.iter().map(to_param).collect()
    }
}

/// Lower `module` (namespace-resolved, then monomorphized), tree-shaking to `entries` when given.
// @sace-calls monomorphize_module
// @sace-calls collect
// @sace-calls resolve_entry
// @sace-calls lower_fn
// @sace-calls mir_params
// @sace-calls resolve
// @sace-calls block_uses_decimal
// @sace-calls contains_decimal
pub(super) fn lower_module(module: &Module, entries: Option<&[&str]>) -> Result<MirModule, MirError> {
    let resolved = sal_core::checker::resolve_module(module);
    let mono = crate::mono::monomorphize_module(&resolved)
        .map_err(|e| MirError::Lower { function: "<monomorphize>".to_string(), message: e.to_string() })?;
    let module = &mono;
    let ctx = ModuleCtx::collect(module)?;
    let mut work: Vec<&str> = Vec::new();
    match entries {
        Some(list) => {
            for &entry in list.iter().rev() {
                let known = |name: &str| ctx.fns.get_key_value(name).map(|(&key, _)| key);
                let Some(key) = super::reach::resolve_entry(entry, known) else {
                    return Err(MirError::EntryNotFound(entry.to_string()));
                };
                work.push(key);
            }
        }
        None => work.extend(ctx.fns.keys().rev().copied()),
    }
    let mut lowered: BTreeMap<&str, MirFunction> = BTreeMap::new();
    let mut refs = TypeRefs::default();
    while let Some(name) = work.pop() {
        let Some(&decl) = ctx.fns.get(name) else { continue };
        if lowered.contains_key(name) {
            continue;
        }
        let mut lowering = FnLower::new(&ctx, decl);
        let func = lowering.lower_fn()?;
        let before: BTreeSet<String> = refs.calls.clone();
        refs.visit_function(&func);
        for callee in refs.calls.difference(&before) {
            if let Some((&key, _)) = ctx.fns.get_key_value(callee.as_str()) {
                work.push(key);
            }
        }
        lowered.insert(name, func);
    }
    let mut out = ctx.tys.clone();
    for item in &module.items {
        match item {
            Item::Fn(f) => out.functions.extend(lowered.remove(f.sig.name.as_str())),
            Item::ExternFn(sig) if entries.is_none() || refs.calls.contains(&sig.name) => {
                let ext = MirExtern { name: sig.name.clone(), params: ctx.mir_params(sig), ret: ctx.resolve(&sig.ret) };
                refs.visit_extern(&ext);
                out.externs.push(ext);
            }
            _ => {}
        }
    }
    if entries.is_some() {
        let keep = refs.aggregate_closure(&out);
        out.records.retain(|n, _| keep.contains(n));
        out.choices.retain(|n, _| keep.contains(n));
        let live_uses_dec = out.functions.iter().any(|f| {
            out.contains_decimal(&f.ret)
                || f.params.iter().any(|p| out.contains_decimal(&p.ty))
                || block_uses_decimal(&f.body, &out)
        }) || out.externs.iter().any(|e| {
            out.contains_decimal(&e.ret)
                || e.params.iter().any(|p| out.contains_decimal(&p.ty))
                || e.name.starts_with("sal_rt_dec_")
        });
        if !live_uses_dec {
            for f in &mut out.functions {
                f.dec_frame = MirDecFrame::Skip;
                f.keep_decimals.clear();
            }
        }
    }
    Ok(out)
}

/// Per-function lowering state: lexical scopes with unique `SAL-MIR` local names.
pub(super) struct FnLower<'m, 'a> {
    pub m: &'m ModuleCtx<'a>,
    pub(super) decl: &'a FnDecl,
    pub(super) scopes: Vec<BTreeMap<String, (String, MirType)>>,
    used: BTreeSet<String>,
    pub(super) ret: MirType,
    pub(super) params: BTreeMap<String, (String, MirType)>,
    pub old_slots: BTreeMap<usize, (String, MirType)>,
    pub in_old_capture: bool,
    /// Preamble statements produced while lowering the current expression (see `flush`).
    pub(super) pre: Vec<MirStmt>,
    /// Owned-temporary declarations flushed before the current statement's preamble.
    pub(super) hoisted: Vec<MirStmt>,
    /// Owned locals `(scope depth, local, type)` dropped when their scope exits.
    pub(super) owned: Vec<(usize, String, MirType)>,
    /// Scope depth outside each enclosing loop (`break` / `continue` drop everything deeper).
    pub(super) loop_depths: Vec<usize>,
    /// Single-use owned compiler temporaries (moved, never cloned, by their one use).
    pub(super) temps: BTreeSet<String>,
    /// Local overwritten by the current assignment, so its one read in the value is a move.
    pub(super) move_candidate: Option<String>,
    /// Owning `take` parameters `ensures` reads: source name -> entry snapshot `(local, type)`.
    pub(super) ens_params: BTreeMap<String, (String, MirType)>,
}

pub(super) fn not(cond: MirExpr) -> MirExpr {
    MirExpr::new(MirType::Bool, MirExprKind::Unary { op: UnaryOp::Not, operand: Box::new(cond) })
}

impl<'m, 'a> FnLower<'m, 'a> {
    fn new(m: &'m ModuleCtx<'a>, decl: &'a FnDecl) -> Self {
        Self {
            m,
            decl,
            scopes: vec![BTreeMap::new()],
            used: BTreeSet::new(),
            ret: m.resolve(&decl.sig.ret),
            params: BTreeMap::new(),
            old_slots: BTreeMap::new(),
            in_old_capture: false,
            pre: Vec::new(),
            hoisted: Vec::new(),
            owned: Vec::new(),
            loop_depths: Vec::new(),
            temps: BTreeSet::new(),
            move_candidate: None,
            ens_params: BTreeMap::new(),
        }
    }

    pub fn err<T>(&self, msg: impl Into<String>) -> Result<T, MirError> {
        Err(MirError::Lower { function: self.decl.sig.name.clone(), message: msg.into() })
    }

    pub(super) fn fresh(&mut self, base: &str) -> String {
        let mut name = base.to_string();
        let mut n = 0u32;
        while self.used.contains(&name) {
            n += 1;
            name = format!("{base}.{n}");
        }
        self.used.insert(name.clone());
        name
    }

    pub(super) fn bind(&mut self, name: &str, ty: MirType) -> String {
        let mir = self.fresh(name);
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), (mir.clone(), ty));
        }
        mir
    }

    /// Lower `e` against `expected` and require a matching storage layout.
    pub fn typed(&mut self, e: &Expr, expected: &MirType, what: &str) -> Result<MirExpr, MirError> {
        let v = self.lower_expr(e, Some(expected))?;
        if !v.ty.same_layout(expected) {
            return self.err(format!("{what} type mismatch: expected {expected:?}, got {:?}", v.ty));
        }
        Ok(v)
    }

    // @sace-calls flush
    // @sace-calls dec_frame
    // @sace-calls lower_return
    // @sace-calls bind
    // @sace-calls fresh
    // @sace-calls not
    // @sace-calls lower_stmts_into
    // @sace-calls own_local
    // @sace-calls owned_value
    // @sace-calls snapshot_ensures_params
    fn lower_fn(&mut self) -> Result<MirFunction, MirError> {
        let mut params = self.m.mir_params(&self.decl.sig);
        for p in &mut params {
            p.name = self.bind(&p.name, p.ty.clone());
            if p.mode == ParamMode::Take {
                self.own_local(&p.name, &p.ty);
            }
        }
        self.params = self.scopes[0].clone();
        let decl = self.decl;
        let mut body = Vec::new();
        for clause in &decl.contracts {
            if let ContractClause::Requires(e, _) = clause {
                let cond = self.lower_expr(e, Some(&MirType::Bool))?;
                self.flush(&mut body);
                body.push(MirStmt::TrapIf { cond: not(cond), code: TRAP_CONTRACT });
            }
        }
        self.snapshot_ensures_params(&mut body);
        self.in_old_capture = true;
        // Literal-only `old(1)` snapshots nothing: it is lowered in place with its use-site hint.
        for (key, inner) in collect_old_exprs(&decl.contracts).into_iter().filter(|(_, e)| !e.is_untyped_numeric()) {
            // The snapshot owns its value (a borrowed `Own`-holding place is deep-cloned), so an
            // overwrite before `ensures` cannot free it; it is dropped with the function scope.
            let value = self.lower_expr(inner, None)?;
            let value = self.owned_value(value);
            self.flush(&mut body);
            let name = self.fresh("old");
            self.own_local(&name, &value.ty);
            self.old_slots.insert(key, (name.clone(), value.ty.clone()));
            body.push(MirStmt::Let { name, ty: value.ty.clone(), value });
        }
        self.in_old_capture = false;
        self.lower_stmts_into(&decl.body, &mut body)?;
        if self.ret == MirType::Unit && !block_terminates(&body) {
            self.lower_return(None, &mut body)?;
        }
        let (frame, keep_decimals) = self.dec_frame(&params);
        let sig = &decl.sig;
        Ok(MirFunction { name: sig.name.clone(), params, ret: self.ret.clone(), pure: sig.effects.is_pure(), body, dec_frame: frame, keep_decimals })
    }

    // @sace-calls mentions_decimal
    // @sace-calls contains_decimal
    fn dec_frame(&self, params: &[MirParam]) -> (MirDecFrame, Vec<String>) {
        let sig = &self.decl.sig;
        let opaque = |ty: &TypeExpr| self.m.mentions_decimal(ty, true, &mut BTreeSet::new());
        let opaque_edit = sig.params.iter().any(|p| p.mode == ParamMode::Edit && opaque(&p.ty));
        if !self.m.uses_decimal || opaque_edit || opaque(&sig.ret) {
            return (MirDecFrame::Skip, Vec::new());
        }
        let keep = params.iter().filter(|p| p.mode == ParamMode::Edit && self.m.tys.contains_decimal(&p.ty));
        let mode = if self.ret == MirType::Decimal { MirDecFrame::KeepReturn } else { MirDecFrame::ReleaseAll };
        (mode, keep.map(|p| p.name.clone()).collect())
    }
}
