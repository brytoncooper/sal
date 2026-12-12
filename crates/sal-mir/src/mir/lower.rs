//! Checked AST → `SAL-MIR` lowering: module collection, layouts, entry reachability,
//! statements, unique local naming, and explicit `requires` / `ensures` / `old(...)` traps.

use super::opt::block_terminates;
use super::refs::{TypeRefs, block_uses_decimal};
use super::{
    MirChoice, MirDecFrame, MirError, MirExpr, MirExprKind, MirExtern, MirField, MirFunction,
    MirModule, MirParam, MirRecord, MirStmt, MirType, MirVariant, TRAP_CONTRACT,
};
use super::ast_helpers::{module_uses_decimal, unwrap_unit_type};
use super::contracts::collect_old_exprs;
use sal_core::ast::{
    ChoiceDecl, ContractClause, Expr, FnDecl, FnSig, Item, Module, ParamMode, RecordDecl, TypeExpr,
    UnaryOp,
};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

/// Most `unit`-alias expansions along one type path (see `ModuleCtx::resolve_at`).
const MAX_UNIT_DEPTH: usize = 32;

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

impl<'a> ModuleCtx<'a> {
    // @sace-calls layout_module
    // @sace-calls resolve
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
                Item::Interface(_) | Item::Test(_) | Item::Law(_) => {}
            }
        }
        // Reject self-referential `unit` aliases before anything resolves through them.
        for name in ctx.units.keys() {
            ctx.resolve_at(&TypeExpr::Named(name.clone()), 0)?;
        }
        // Offsets, sizes and variant tags are placeholders until `layout_module` assigns them.
        let field = |name: &str, ty: &TypeExpr| MirField { name: name.to_string(), ty: ctx.resolve(ty), offset: 0 };
        let mut tys = MirModule::default();
        for (name, decl) in &ctx.record_decls {
            let fields = decl.fields.iter().map(|f| field(&f.name, &f.ty)).collect();
            tys.records.insert(name.clone(), MirRecord { name: name.clone(), fields, size: 0, align: 0 });
        }
        for (name, decl) in &ctx.choice_decls {
            let variants = decl
                .variants
                .iter()
                .map(|v| MirVariant { name: v.name.clone(), tag: 0, fields: v.fields.iter().map(|f| field(&f.name, &f.ty)).collect() })
                .collect();
            tys.choices.insert(name.clone(), MirChoice { name: name.clone(), variants, size: 0, align: 0, tag_bytes: 0 });
        }
        for (name, base) in &ctx.units {
            tys.units.insert(name.clone(), ctx.resolve(base));
        }
        ctx.variants = super::layout::layout_module(&mut tys)?;
        ctx.tys = tys;
        Ok(ctx)
    }

    // @sace-calls resolve_at
    /// Resolve a source type (through `unit` aliases and `Secret<T>`) to its `SAL-MIR` type.
    /// [`Self::collect`] depth-checks every `unit` alias first, so the fallback is unreachable.
    pub fn resolve(&self, ty: &TypeExpr) -> MirType {
        self.resolve_at(ty, 0).unwrap_or(MirType::Handle)
    }

    // @sace-calls unwrap_unit_type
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
            TypeExpr::Fn { .. } => false,
        }
    }

    fn mir_params(&self, sig: &FnSig) -> Vec<MirParam> {
        let to_param = |p: &sal_core::ast::Param| MirParam { name: p.name.clone(), ty: self.resolve(&p.ty), mode: p.mode };
        sig.params.iter().map(to_param).collect()
    }
    // @sace-calls unwrap_unit_type
    // @sace-calls resolve_at
    /// [`Self::resolve`] after `depth` `unit`-alias expansions: a self-referential alias
    /// (`unit A: Array<A, 2>`, `unit A: Own<A>`) fails with [`MirError::Lower`] once one type
    /// path expands more than [`MAX_UNIT_DEPTH`] aliases, instead of overflowing the stack.
    fn resolve_at(&self, ty: &TypeExpr, depth: usize) -> Result<MirType, MirError> {
        // Only `unit` expansions count (not `Secret<T>` peeling): finite types nest freely.
        let mut head = ty;
        while let TypeExpr::Generic { name, args } = head
            && let [inner] = args.as_slice()
            && name == "Secret"
        {
            head = inner;
        }
        let depth = depth + usize::from(matches!(head, TypeExpr::Named(n) if self.units.contains_key(n)));
        if depth > MAX_UNIT_DEPTH {
            return Err(MirError::Lower {
                function: "<types>".to_string(),
                message: format!("`unit` aliases nest more than {MAX_UNIT_DEPTH} levels deep (self-referential `unit`?)"),
            });
        }
        Ok(match unwrap_unit_type(ty, &self.units) {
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
                let mut args = args.iter().map(|a| self.resolve_at(a, depth)).collect::<Result<Vec<_>, _>>()?;
                match (name.as_str(), args.len()) {
                    ("Own", 1) => MirType::Own(Box::new(args.remove(0))),
                    ("Slice", 1) => MirType::Slice(Box::new(args.remove(0))),
                    ("List" | "Set" | "Queue" | "Pool" | "Id", 1) | ("Map", 2) => MirType::Container(name.clone(), args),
                    _ => MirType::Handle,
                }
            }
            TypeExpr::Array { elem, size } => MirType::Array(Box::new(self.resolve_at(elem, depth)?), *size),
            TypeExpr::Fn { .. } => {
                return Err(MirError::Lower {
                    function: "<types>".to_string(),
                    message: "function types are unsupported in SAL-MIR lowering".to_string(),
                });
            }
        })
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

#[cfg(test)]
mod tests {
    use crate::mir::{MirError, MirType, lower_module_to_mir};
    use sal_core::parse_module;

    // @sace-calls lower_module_to_mir
    /// Neon P2-2: a self-referential `unit` alias (through an array, a box, or an alias chain)
    /// in an unchecked AST fails with a clean `MirError` instead of overflowing the stack.
    #[test]
    fn recursive_unit_aliases_fail_cleanly() -> Result<(), String> {
        for units in ["unit A: Array<A, 2>\n", "unit A: Own<A>\n", "unit A: Array<B, 2>\nunit B: Secret<A>\n"] {
            let module = parse_module(&format!("{units}function f() returns Int do return 0 end\n")).map_err(|e| e.to_string())?;
            assert!(matches!(lower_module_to_mir(&module, None), Err(MirError::Lower { .. })), "{units}");
        }
        // Only `unit` expansions count toward the cap: 40 unit-free `Secret<Array<..>>` layers resolve.
        let deep = (0..40).fold("Int".to_string(), |t, _| format!("Secret<Array<{t}, 1>>"));
        let module = parse_module(&format!("function f(a: {deep}) returns Int do return 0 end\n")).map_err(|e| e.to_string())?;
        let mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
        let mut ty = mir.functions.first().and_then(|f| f.params.first()).map(|p| p.ty.clone()).ok_or("missing param")?;
        for _ in 0..40 {
            let MirType::Array(elem, 1) = ty else { return Err(format!("expected Array<_, 1>, got {ty:?}")) };
            ty = *elem;
        }
        assert!(matches!(ty, MirType::Int(_)), "{ty:?}");
        Ok(())
    }
}
