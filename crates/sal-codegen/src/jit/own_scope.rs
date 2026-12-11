//! Scope-exit drops and the owning / borrowing sinks of the `Own<T>` discipline (see `own`).
//!
//! Every lexical scope (function body, branch arm, loop body) records the managed values it
//! owns: `let` locals, `take` parameters and fresh temporaries consumed by borrowing sinks.
//! Falling off a scope drops its values; `return` drops every scope, `break` / `continue`
//! every scope inside the loop. Temporaries use a drop flag (a Cranelift variable, implicitly
//! zero on paths that never set it) and drop their previous value before being refilled, so
//! short-circuit operands and loop-carried temporaries never leak or double-free. Values under
//! construction (constructor fields, `take` call arguments) are *guarded* until their siblings
//! finish, so a sibling's early exit (`try`) drops them, then released to their new owner.

use super::lower::{FnLowerer, LocalSlot, SlotAddr};
use super::own::OwnOp;
use super::{JitError, JitType};
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, StackSlot, Type, Value, types};
use cranelift_frontend::Variable;
use cranelift_module::Module as ClifModule;
use sal_core::ast::{Expr, ParamMode, TypeExpr};

/// One managed value owned by a scope.
#[derive(Debug, Clone)]
pub(crate) enum Owned {
    /// An `Own` handle held in a variable (`0` = nothing to drop).
    Handle(Variable),
    /// An aggregate in a stack slot, live while `flag != 0`.
    Agg { ty: TypeExpr, slot: StackSlot, flag: Variable },
    /// An aggregate at the address held in `ptr` (`0` = nothing to drop).
    Ptr { ty: TypeExpr, ptr: Variable },
}

/// A guarded value under construction: its drop variable and that variable's type.
pub(crate) type OwnGuard = (Variable, Type);

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    pub(crate) fn own_scope_push(&mut self) {
        self.own_scopes.push(Vec::new());
    }

    /// Closes the innermost scope, dropping its values when control can fall off it.
    // @sace-calls own_emit_drop
    pub(crate) fn own_scope_pop(&mut self) -> Result<(), JitError> {
        let Some(scope) = self.own_scopes.pop() else { return Ok(()) };
        if !self.terminated {
            for owned in scope.iter().rev() {
                self.own_emit_drop(owned, true)?;
            }
        }
        Ok(())
    }

    /// Drops every value of scopes `depth..` (innermost first) before a jump out of them.
    // @sace-calls own_emit_drop
    pub(crate) fn own_drop_from(&mut self, depth: usize) -> Result<(), JitError> {
        let pending: Vec<Owned> = self.own_scopes.iter().skip(depth).rev().flat_map(|s| s.iter().rev().cloned()).collect();
        for owned in &pending {
            self.own_emit_drop(owned, true)?;
        }
        Ok(())
    }

    // @sace-calls own_apply
    // @sace-calls rt_plain
    fn own_emit_drop(&mut self, owned: &Owned, reset: bool) -> Result<(), JitError> {
        match owned {
            Owned::Handle(var) => {
                let h = self.builder.use_var(*var);
                let _ = self.rt_plain("sal_rt_own_drop", &[h])?;
                if reset {
                    let zero = self.builder.ins().iconst(types::I64, 0);
                    self.builder.def_var(*var, zero);
                }
            }
            Owned::Agg { ty, slot, flag } => {
                let (live, done) = (self.builder.create_block(), self.builder.create_block());
                let set = self.builder.use_var(*flag);
                self.builder.ins().brif(set, live, &[], done, &[]);
                self.builder.switch_to_block(live);
                self.builder.seal_block(live);
                let addr = self.builder.ins().stack_addr(self.env.ptr_ty, *slot, 0);
                self.own_apply(ty, addr, OwnOp::Drop)?;
                if reset {
                    let zero = self.builder.ins().iconst(types::I64, 0);
                    self.builder.def_var(*flag, zero);
                }
                self.builder.ins().jump(done, &[]);
                self.builder.switch_to_block(done);
                self.builder.seal_block(done);
            }
            Owned::Ptr { ty, ptr } => {
                let (live, done) = (self.builder.create_block(), self.builder.create_block());
                let addr = self.builder.use_var(*ptr);
                self.builder.ins().brif(addr, live, &[], done, &[]);
                self.builder.switch_to_block(live);
                self.builder.seal_block(live);
                self.own_apply(ty, addr, OwnOp::Drop)?;
                if reset {
                    let zero = self.builder.ins().iconst(self.env.ptr_ty, 0);
                    self.builder.def_var(*ptr, zero);
                }
                self.builder.ins().jump(done, &[]);
                self.builder.switch_to_block(done);
                self.builder.seal_block(done);
            }
        }
        Ok(())
    }

    /// Guards owned value `at` of type `ty` (a handle when `scalar`, else an aggregate address)
    /// in the innermost scope until [`Self::own_release`]; `None` when `ty` holds no handles.
    // @sace-calls is_managed
    // @sace-calls own_push_owned
    pub(crate) fn own_guard(&mut self, ty: &TypeExpr, at: Value, scalar: bool) -> Result<Option<OwnGuard>, JitError> {
        if !self.is_managed(ty)? {
            return Ok(None);
        }
        let var_ty = if scalar { types::I64 } else { self.env.ptr_ty };
        let var = self.builder.declare_var(var_ty);
        self.builder.def_var(var, at);
        self.own_push_owned(if scalar { Owned::Handle(var) } else { Owned::Ptr { ty: ty.clone(), ptr: var } });
        Ok(Some((var, var_ty)))
    }

    /// Guards the owned field of type `ty` just stored at `base + offset` (see `own_guard`).
    // @sace-calls is_managed
    // @sace-calls own_guard
    pub(crate) fn own_guard_field(&mut self, ty: &TypeExpr, base: Value, offset: i32) -> Result<Option<OwnGuard>, JitError> {
        if !self.is_managed(ty)? {
            return Ok(None);
        }
        let kind = super::jit_type_of(ty, self.env.units, self.env.records, self.env.choices);
        if matches!(kind, JitType::Scalar(_)) {
            let h = self.builder.ins().load(types::I64, MemFlagsData::trusted(), base, offset);
            return self.own_guard(ty, h, true);
        }
        let at = super::choice::offset_ptr(self.builder, base, offset);
        self.own_guard(ty, at, false)
    }

    /// Hands guarded values on to their new owner: their scope no longer drops them.
    pub(crate) fn own_release(&mut self, guards: &[OwnGuard]) {
        for &(var, ty) in guards {
            let zero = self.builder.ins().iconst(ty, 0);
            self.builder.def_var(var, zero);
        }
    }

    fn own_push_owned(&mut self, owned: Owned) {
        if let Some(scope) = self.own_scopes.last_mut() {
            scope.push(owned);
        }
    }

    /// Makes the innermost scope own local `name` (a `let` binding or `take` parameter).
    // @sace-calls is_managed
    // @sace-calls own_register_slot
    pub(crate) fn own_register_local(&mut self, name: &str, ty: &TypeExpr) -> Result<(), JitError> {
        match self.locals.get(name).cloned() {
            Some(slot) => self.own_register_slot(name, ty, &slot),
            None if self.is_managed(ty)? => self.err(format!("cannot own managed local `{name}`")),
            None => Ok(()),
        }
    }

    /// Makes the innermost scope own the value of type `ty` held in `slot` (named `what`).
    // @sace-calls is_managed
    // @sace-calls own_push_owned
    pub(crate) fn own_register_slot(&mut self, what: &str, ty: &TypeExpr, slot: &LocalSlot) -> Result<(), JitError> {
        if !self.is_managed(ty)? {
            return Ok(());
        }
        match slot.clone() {
            LocalSlot::Scalar { var, .. } => self.own_push_owned(Owned::Handle(var)),
            LocalSlot::Record { addr: SlotAddr::Stack(slot), .. } | LocalSlot::Choice { addr: SlotAddr::Stack(slot), .. } => {
                let flag = self.builder.declare_var(types::I64);
                let one = self.builder.ins().iconst(types::I64, 1);
                self.builder.def_var(flag, one);
                self.own_push_owned(Owned::Agg { ty: ty.clone(), slot, flag });
            }
            _ => return self.err(format!("cannot own managed local `{what}`")),
        }
        Ok(())
    }

    /// True when `name` is a local owned by the innermost scope (any open scope with `all`).
    pub(crate) fn own_is_owned_local(&self, name: &str, all: bool) -> bool {
        let hit = |owned: &Owned| match (owned, self.locals.get(name)) {
            (Owned::Handle(v), Some(LocalSlot::Scalar { var, .. })) => v == var,
            (Owned::Agg { slot, .. }, Some(LocalSlot::Record { addr: SlotAddr::Stack(s), .. } | LocalSlot::Choice { addr: SlotAddr::Stack(s), .. })) => slot == s,
            _ => false,
        };
        if all {
            return self.own_scopes.iter().flatten().any(hit);
        }
        self.own_scopes.last().is_some_and(|scope| scope.iter().any(hit))
    }

    /// Fresh values: the producer owns every handle (`own`, calls, constructors, branch values).
    pub(crate) fn is_fresh(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Call { callee, .. } => {
                callee == "own"
                    || self.env.fn_sigs.contains_key(callee)
                    || self.env.record_decls.contains_key(callee)
                    || self.env.variants.contains_key(callee)
            }
            Expr::Var(name, _) => !self.locals.contains_key(name) && self.env.variants.contains_key(name),
            Expr::If { .. } | Expr::Match { .. } | Expr::ArrayLit { .. } => true,
            Expr::UnitWrap { expr, .. } => self.is_fresh(expr),
            _ => false,
        }
    }

    /// Nulls the `Own` handles of place `expr` after its value was moved out.
    // @sace-calls infer_type
    // @sace-calls own_apply
    // @sace-calls resolve_field_place
    pub(crate) fn own_move_out(&mut self, expr: &Expr) -> Result<(), JitError> {
        let Some(ty) = self.infer_type(expr) else { return Ok(()) };
        let zero = self.builder.ins().iconst(types::I64, 0);
        match expr {
            Expr::Var(name, _) => match self.locals.get(name).cloned() {
                Some(LocalSlot::Scalar { var, .. }) => self.builder.def_var(var, zero),
                Some(LocalSlot::EditScalar { ptr_var, .. }) => {
                    let ptr = self.builder.use_var(ptr_var);
                    self.builder.ins().store(cranelift_codegen::ir::MemFlagsData::trusted(), zero, ptr, 0);
                }
                Some(LocalSlot::Record { addr, .. } | LocalSlot::Choice { addr, .. } | LocalSlot::Array { addr, .. }) => {
                    let base = self.record_addr_val(&addr);
                    self.own_apply(&ty, base, OwnOp::Zero)?;
                }
                None => {}
            },
            Expr::FieldAccess { base, field, .. } => match self.resolve_field_place(base, field, false)? {
                Some((ptr, off, JitType::Scalar(_))) => {
                    self.builder.ins().store(cranelift_codegen::ir::MemFlagsData::trusted(), zero, ptr, off);
                }
                Some((ptr, off, _)) => {
                    let at = super::choice::offset_ptr(self.builder, ptr, off);
                    self.own_apply(&ty, at, OwnOp::Zero)?;
                }
                None => {}
            },
            _ => {}
        }
        Ok(())
    }

    /// Owning sink for a scalar: an owned handle (clone of a borrowed one, or moved by `take`).
    // @sace-calls expr_managed
    // @sace-calls is_fresh
    // @sace-calls own_clone_handle
    // @sace-calls own_move_out
    pub(crate) fn own_scalar_sink(&mut self, expr: &Expr, mode: ParamMode, val: Value) -> Result<Value, JitError> {
        if self.expr_managed(expr)?.is_none() || self.is_fresh(expr) {
            return Ok(val);
        }
        if mode == ParamMode::Take && expr.place_path().is_some() {
            self.own_move_out(expr)?;
            return Ok(val);
        }
        self.own_clone_handle(val)
    }

    /// Owning sink for an aggregate of type `ty` just written to `dst`.
    // @sace-calls is_fresh
    // @sace-calls is_managed
    // @sace-calls own_apply
    // @sace-calls own_move_out
    pub(crate) fn own_agg_sink(&mut self, expr: &Expr, mode: ParamMode, ty: &TypeExpr, dst: Value) -> Result<(), JitError> {
        if !self.is_managed(ty)? || self.is_fresh(expr) {
            return Ok(());
        }
        if mode == ParamMode::Take && expr.place_path().is_some() {
            return self.own_move_out(expr);
        }
        self.own_apply(ty, dst, OwnOp::Clone)
    }

    /// `ParamMode::Take` when delivering `expr` out of its scope (a `return` with `all`, else a
    /// branch value) can move an owned local that is about to be dropped instead of cloning it.
    /// A `return` under `ensures` clones instead: the clauses still read the local afterwards.
    // @sace-calls has_ensures
    // @sace-calls own_is_owned_local
    pub(crate) fn own_return_mode(&self, expr: &Expr, all: bool) -> ParamMode {
        if all && self.has_ensures() {
            return ParamMode::Read;
        }
        match expr {
            Expr::Var(name, _) if self.own_is_owned_local(name, all) => ParamMode::Take,
            _ => ParamMode::Read,
        }
    }

    /// Assignment of a managed scalar: the owned new value, after dropping the `old` one.
    // @sace-calls own_scalar_sink
    // @sace-calls rt_plain
    pub(crate) fn own_replace(&mut self, managed: bool, value: &Expr, rhs: Value, old: Value) -> Result<Value, JitError> {
        if !managed {
            return Ok(rhs);
        }
        let new = self.own_scalar_sink(value, ParamMode::Read, rhs)?;
        let _ = self.rt_plain("sal_rt_own_drop", &[old])?;
        Ok(new)
    }

    /// Assignment of a managed aggregate to local / field `target`: the owned new value is built
    /// in a temporary, the old value dropped, then copied in. `false` when `target` is no
    /// aggregate place (the caller lowers it normally).
    // @sace-calls agg_size
    // @sace-calls own_agg_sink
    // @sace-calls own_apply
    // @sace-calls resolve_field_place
    pub(crate) fn own_store_agg(&mut self, target: &Expr, value: &Expr, ty: &TypeExpr) -> Result<bool, JitError> {
        let kind = super::jit_type_of(ty, self.env.units, self.env.records, self.env.choices);
        if matches!(kind, JitType::Scalar(_)) {
            return Ok(false);
        }
        let dst = match target {
            Expr::Var(name, _) => match self.locals.get(name).cloned() {
                Some(LocalSlot::Record { addr, .. } | LocalSlot::Choice { addr, .. } | LocalSlot::Array { addr, .. }) => self.record_addr_val(&addr),
                _ => return Ok(false),
            },
            Expr::FieldAccess { base, field, .. } => match self.resolve_field_place(base, field, false)? {
                Some((ptr, off, k)) if !matches!(k, JitType::Scalar(_)) => super::choice::offset_ptr(self.builder, ptr, off),
                _ => return Ok(false),
            },
            _ => return Ok(false),
        };
        let size = self.agg_size(&kind);
        let (_, tmp) = self.alloc_record_slot(size);
        self.lower_agg_into(value, &kind, tmp)?;
        self.own_agg_sink(value, ParamMode::Read, ty, tmp)?;
        self.own_apply(ty, dst, OwnOp::Drop)?;
        super::choice::copy_slot_bytes(self.builder, tmp, dst, size);
        Ok(true)
    }

    /// Borrowing sink for a scalar: a fresh handle is kept alive until scope exit, then dropped.
    // @sace-calls expr_managed
    // @sace-calls is_fresh
    // @sace-calls own_push_owned
    // @sace-calls rt_plain
    pub(crate) fn own_borrow_scalar(&mut self, expr: &Expr, val: Value) -> Result<Value, JitError> {
        if self.expr_managed(expr)?.is_none() || !self.is_fresh(expr) {
            return Ok(val);
        }
        let var = self.builder.declare_var(types::I64);
        let previous = self.builder.use_var(var);
        let _ = self.rt_plain("sal_rt_own_drop", &[previous])?;
        self.builder.def_var(var, val);
        self.own_push_owned(Owned::Handle(var));
        Ok(val)
    }

    /// Borrowing sink for an aggregate: `expr` evaluated into a new temporary slot, owned by
    /// the innermost scope when it is fresh and managed. Returns the slot address.
    // @sace-calls agg_size
    // @sace-calls infer_type
    // @sace-calls is_fresh
    // @sace-calls is_managed
    // @sace-calls own_apply
    // @sace-calls own_push_owned
    pub(crate) fn own_temp_agg(&mut self, expr: &Expr, kind: &JitType) -> Result<Value, JitError> {
        let (slot, addr) = self.alloc_record_slot(self.agg_size(kind));
        let managed = match self.infer_type(expr) {
            Some(ty) if self.is_fresh(expr) && self.is_managed(&ty)? => Some(ty),
            _ => None,
        };
        let Some(ty) = managed else {
            self.lower_agg_into(expr, kind, addr)?;
            return Ok(addr);
        };
        let flag = self.builder.declare_var(types::I64);
        let stale = Owned::Agg { ty: ty.clone(), slot, flag };
        self.own_emit_drop(&stale, true)?;
        self.lower_agg_into(expr, kind, addr)?;
        let one = self.builder.ins().iconst(types::I64, 1);
        self.builder.def_var(flag, one);
        self.own_push_owned(stale);
        Ok(addr)
    }
}
