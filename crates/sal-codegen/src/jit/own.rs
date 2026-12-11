//! Value-semantic `Own<T>` boxes over the `sal_rt_own_*` runtime: a box is an `i64` handle to
//! a fixed array of 64-bit payload words, whose marked child slots hold nested `Own` handles.
//!
//! Ownership discipline (see `own_scope` for drops): an expression of a managed type (one that
//! holds `Own` handles) is either *fresh* (`own(...)`, calls, constructors, `if` / `match`
//! values: the producer owns every handle) or *borrowed* (locals, fields, payload bindings,
//! `unbox` views: the handles belong to someone else). Owning sinks (`let`, assignment,
//! `return`, constructor fields, `own`) deep-clone borrowed values; `take` moves them by nulling
//! the source place. Borrowing sinks (read parameters, `match` scrutinees, field bases) register
//! fresh temporaries for a drop at scope exit. Runtime handles are never reused, so dropping a
//! stale or null handle is a no-op.

use super::lower::FnLowerer;
use super::src_types::own_inner;
use super::{ClifScalar, JitError, JitType, jit_type_of};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, StackSlotData, StackSlotKind, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{CallArg, Expr, TypeExpr};

/// One `Own` handle word of an aggregate value: byte `offset` from the value's base, live only
/// while every `(tag offset, tag)` condition holds (choice payloads share storage).
#[derive(Debug, Clone)]
pub(crate) struct OwnWord {
    pub offset: i32,
    pub conds: Vec<(i32, i64)>,
}

/// What to do with each live handle word of a value in memory.
#[derive(Debug, Clone, Copy)]
pub(crate) enum OwnOp {
    /// Replace each non-null handle with a deep clone.
    Clone,
    /// Free each handle (null and stale handles are ignored by the runtime).
    Drop,
    /// Null each handle (the value was moved out).
    Zero,
    /// Mark each handle's word as a child slot of box `.0` (base offset 0 = word 0).
    Mark(Value),
}

/// Containers and frame-scoped `Decimal` handles cannot live inside a box yet.
fn unboxable(ty: &TypeExpr) -> Option<&'static str> {
    match ty {
        TypeExpr::Named(n) if n == "Decimal" => Some("Decimal"),
        TypeExpr::Named(n) if n == "Bytes" => Some("Bytes"),
        TypeExpr::Named(n) if n == "StrSlice" => Some("StrSlice"),
        TypeExpr::Generic { name, .. } if matches!(name.as_str(), "List" | "Map" | "Set" | "Queue" | "Pool" | "Slice") => {
            Some("container")
        }
        _ => None,
    }
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// Every `Own` handle word of a value of type `ty` (the value itself for `Own<T>`), never
    /// descending into a box. Fails closed on shapes the runtime ABI cannot hold yet.
    // @sace-calls collect_own_words
    pub(crate) fn own_words(&self, ty: &TypeExpr) -> Result<Vec<OwnWord>, JitError> {
        let mut out = Vec::new();
        self.collect_own_words(ty, 0, &[], &mut out, 0)?;
        Ok(out)
    }

    /// True when a value of `ty` holds `Own` handles.
    // @sace-calls own_words
    pub(crate) fn is_managed(&self, ty: &TypeExpr) -> Result<bool, JitError> {
        if !self.env.uses_own {
            return Ok(false);
        }
        Ok(!self.own_words(ty)?.is_empty())
    }

    /// `is_managed` for an expression of (inferred) type; `false` when the type is unknown.
    // @sace-calls infer_type
    // @sace-calls is_managed
    pub(crate) fn expr_managed(&self, expr: &Expr) -> Result<Option<TypeExpr>, JitError> {
        if !self.env.uses_own {
            return Ok(None);
        }
        match self.infer_type(expr) {
            Some(ty) if self.is_managed(&ty)? => Ok(Some(ty)),
            _ => Ok(None),
        }
    }

    // @sace-calls base_type
    // @sace-calls contains_unboxable
    fn collect_own_words(&self, ty: &TypeExpr, base: i32, conds: &[(i32, i64)], out: &mut Vec<OwnWord>, depth: usize) -> Result<(), JitError> {
        if depth > 64 {
            return self.err(format!("`{ty}` nests too deeply for `Own` lowering"));
        }
        match self.base_type(ty) {
            t if own_inner(&t).is_some() => {
                if let Some(inner) = own_inner(&t)
                    && let Some(what) = self.contains_unboxable(inner, &mut Vec::new())?
                {
                    return self.err(format!("`Own<{inner}>`: a {what} cannot be boxed by the native runtime yet"));
                }
                out.push(OwnWord { offset: base, conds: conds.to_vec() });
            }
            TypeExpr::Named(n) if self.env.records.contains_key(&n) => {
                let (Some(layout), Some(decl)) = (self.env.records.get(&n), self.env.record_decls.get(&n)) else {
                    return Ok(());
                };
                for field in &decl.fields {
                    let Some(f) = layout.field_offsets.get(&field.name) else { continue };
                    self.collect_own_words(&field.ty, base + f.offset, conds, out, depth + 1)?;
                }
            }
            TypeExpr::Named(n) if self.env.choices.contains_key(&n) => {
                let (Some(layout), Some(decl)) = (self.env.choices.get(&n), self.env.choice_decls.get(&n)) else {
                    return Ok(());
                };
                for variant in &decl.variants {
                    let Some(v) = layout.variants.iter().find(|v| v.name == variant.name) else { continue };
                    let mut inner = conds.to_vec();
                    inner.push((base, v.tag));
                    for field in &variant.fields {
                        let Some(f) = v.fields.iter().find(|f| f.name == field.name) else { continue };
                        self.collect_own_words(&field.ty, base + f.offset, &inner, out, depth + 1)?;
                    }
                }
            }
            TypeExpr::Array { elem, .. } => {
                let mut probe = Vec::new();
                self.collect_own_words(&elem, 0, &[], &mut probe, depth + 1)?;
                if !probe.is_empty() {
                    return self.err(format!("fixed-size arrays of `{elem}` (holding `Own` boxes) are not supported natively yet"));
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// The first part of payload type `ty` the native runtime cannot box (a container, `Decimal`,
    /// `Bytes` or view), searched through records, choices, arrays and nested `Own` payloads.
    /// `path` holds the records / choices being searched (recursive types close through `Own`).
    // @sace-calls base_type
    // @sace-calls contains_unboxable
    // @sace-calls unboxable
    fn contains_unboxable(&self, ty: &TypeExpr, path: &mut Vec<String>) -> Result<Option<&'static str>, JitError> {
        if path.len() > 64 {
            return self.err(format!("`{ty}` nests too deeply for `Own` lowering"));
        }
        let base = self.base_type(ty);
        if let Some(what) = unboxable(&base) {
            return Ok(Some(what));
        }
        let parts: Vec<TypeExpr> = match &base {
            TypeExpr::Named(n) if path.contains(n) => return Ok(None),
            TypeExpr::Named(n) => match (self.env.record_decls.get(n), self.env.choice_decls.get(n)) {
                (Some(rec), _) => rec.fields.iter().map(|f| f.ty.clone()).collect(),
                (None, Some(choice)) => choice.variants.iter().flat_map(|v| v.fields.iter().map(|f| f.ty.clone())).collect(),
                (None, None) => return Ok(None),
            },
            TypeExpr::Array { elem, .. } => vec![(**elem).clone()],
            TypeExpr::Generic { .. } => own_inner(&base).cloned().into_iter().collect(),
        };
        let named = matches!(base, TypeExpr::Named(_));
        if let TypeExpr::Named(n) = &base {
            path.push(n.clone());
        }
        let mut found = None;
        for part in &parts {
            found = self.contains_unboxable(part, path)?;
            if found.is_some() {
                break;
            }
        }
        if named {
            path.pop();
        }
        Ok(found)
    }

    /// Calls runtime `symbol` with `i64` arguments, bailing out on a sticky runtime trap.
    pub(crate) fn rt_checked(&mut self, symbol: &'static str, args: &[Value]) -> Result<Value, JitError> {
        let out = self.builtins.call_rt_i64(self.fn_name, symbol, args, self.builder, self.jit_module)?;
        self.bail_if_arith_error()?;
        Ok(out)
    }

    /// Calls runtime `symbol` (which cannot trap) with `i64` arguments.
    pub(crate) fn rt_plain(&mut self, symbol: &'static str, args: &[Value]) -> Result<Value, JitError> {
        self.builtins.call_rt_i64(self.fn_name, symbol, args, self.builder, self.jit_module)
    }

    /// A deep clone of handle `h` (null stays null).
    pub(crate) fn own_clone_handle(&mut self, h: Value) -> Result<Value, JitError> {
        let (clone_block, merge) = (self.builder.create_block(), self.builder.create_block());
        let out = self.builder.append_block_param(merge, types::I64);
        let zero = self.builder.ins().iconst(types::I64, 0);
        let is_null = self.builder.ins().icmp_imm_s(IntCC::Equal, h, 0);
        self.builder.ins().brif(is_null, merge, &[zero.into()], clone_block, &[]);
        self.builder.switch_to_block(clone_block);
        self.builder.seal_block(clone_block);
        let copy = self.rt_checked("sal_rt_own_clone", &[h])?;
        self.builder.ins().jump(merge, &[copy.into()]);
        self.builder.switch_to_block(merge);
        self.builder.seal_block(merge);
        Ok(out)
    }

    /// Applies `op` to every live handle word of a `ty` value stored at `base`.
    // @sace-calls own_clone_handle
    // @sace-calls own_words
    // @sace-calls rt_checked
    // @sace-calls rt_plain
    pub(crate) fn own_apply(&mut self, ty: &TypeExpr, base: Value, op: OwnOp) -> Result<(), JitError> {
        for word in self.own_words(ty)? {
            let skip = self.builder.create_block();
            for &(tag_off, tag) in &word.conds {
                let cur = self.builder.ins().load(types::I64, MemFlagsData::trusted(), base, tag_off);
                let hit = self.builder.ins().icmp_imm_s(IntCC::Equal, cur, tag);
                let next = self.builder.create_block();
                self.builder.ins().brif(hit, next, &[], skip, &[]);
                self.builder.switch_to_block(next);
                self.builder.seal_block(next);
            }
            match op {
                OwnOp::Clone => {
                    let h = self.builder.ins().load(types::I64, MemFlagsData::trusted(), base, word.offset);
                    let copy = self.own_clone_handle(h)?;
                    self.builder.ins().store(MemFlagsData::trusted(), copy, base, word.offset);
                }
                OwnOp::Drop => {
                    let h = self.builder.ins().load(types::I64, MemFlagsData::trusted(), base, word.offset);
                    let _ = self.rt_plain("sal_rt_own_drop", &[h])?;
                }
                OwnOp::Zero => {
                    let zero = self.builder.ins().iconst(types::I64, 0);
                    self.builder.ins().store(MemFlagsData::trusted(), zero, base, word.offset);
                }
                OwnOp::Mark(boxed) => {
                    let slot = self.builder.ins().iconst(types::I64, i64::from(word.offset / 8));
                    let _ = self.rt_checked("sal_rt_own_mark_child", &[boxed, slot])?;
                }
            }
            self.builder.ins().jump(skip, &[]);
            self.builder.switch_to_block(skip);
            self.builder.seal_block(skip);
        }
        Ok(())
    }

    /// A scalar as one 64-bit payload word (sign / zero extension, float bit patterns).
    pub(crate) fn scalar_to_word(&mut self, val: Value, scalar: ClifScalar) -> Value {
        match scalar {
            ClifScalar::F64 | ClifScalar::F32 => {
                // Through memory: the low bytes hold the IEEE bit pattern, the rest stay zero.
                let slot = self.builder.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3));
                let addr = self.builder.ins().stack_addr(self.env.ptr_ty, slot, 0);
                let zero = self.builder.ins().iconst(types::I64, 0);
                self.builder.ins().store(MemFlagsData::trusted(), zero, addr, 0);
                self.builder.ins().store(MemFlagsData::trusted(), val, addr, 0);
                self.builder.ins().load(types::I64, MemFlagsData::trusted(), addr, 0)
            }
            other => super::numeric::widen_int_to_i64(self.builder, val, other),
        }
    }

    /// A payload word read back as `scalar` (the inverse of [`Self::scalar_to_word`]).
    pub(crate) fn word_to_scalar(&mut self, word: Value, scalar: ClifScalar) -> Value {
        match scalar {
            ClifScalar::F64 | ClifScalar::F32 => {
                let ty = if scalar == ClifScalar::F64 { types::F64 } else { types::F32 };
                let slot = self.builder.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3));
                let addr = self.builder.ins().stack_addr(self.env.ptr_ty, slot, 0);
                self.builder.ins().store(MemFlagsData::trusted(), word, addr, 0);
                self.builder.ins().load(ty, MemFlagsData::trusted(), addr, 0)
            }
            ClifScalar::Int(w) if w.bit_width() < 64 => super::numeric::narrow_i64_to_scalar(self.builder, word, scalar),
            _ => word,
        }
    }

    /// `own(value)`: a fresh box holding an owned copy of `value` (moved when written `take`).
    // @sace-calls agg_size
    // @sace-calls infer_type
    // @sace-calls own_apply
    // @sace-calls own_scalar_sink
    // @sace-calls own_agg_sink
    // @sace-calls own_words
    // @sace-calls rt_checked
    // @sace-calls scalar_to_word
    pub(crate) fn lower_own(&mut self, args: &[CallArg]) -> Result<(Value, ClifScalar), JitError> {
        let [arg] = args else { return self.err("`own` expects one argument") };
        let Some(ty) = self.infer_type(&arg.expr) else {
            return self.err("cannot determine the payload type of `own(...)`");
        };
        let boxed_ty = TypeExpr::Generic { name: "Own".into(), args: vec![ty.clone()] };
        let _ = self.own_words(&boxed_ty)?;
        let kind = jit_type_of(&ty, self.env.units, self.env.records, self.env.choices);
        if let JitType::Scalar(scalar) = kind {
            let (val, actual) = self.lower_scalar_expr_hint(&arg.expr, Some(scalar))?;
            let val = self.own_scalar_sink(&arg.expr, arg.mode, val)?;
            let word = self.scalar_to_word(val, actual);
            let one = self.builder.ins().iconst(types::I64, 1);
            let h = self.rt_checked("sal_rt_own_new", &[one])?;
            let slot = self.builder.ins().iconst(types::I64, 0);
            let _ = self.rt_checked("sal_rt_own_set_word", &[h, slot, word])?;
            if own_inner(&self.base_type(&ty)).is_some() {
                let _ = self.rt_checked("sal_rt_own_mark_child", &[h, slot])?;
            }
            return Ok((h, ClifScalar::Handle));
        }
        let size = self.agg_size(&kind);
        let (_, tmp) = self.alloc_record_slot(size);
        self.lower_agg_into(&arg.expr, &kind, tmp)?;
        self.own_agg_sink(&arg.expr, arg.mode, &ty, tmp)?;
        let words = i64::from(size / 8);
        let count = self.builder.ins().iconst(types::I64, words);
        let h = self.rt_checked("sal_rt_own_new", &[count])?;
        for i in 0..words {
            let word = self.builder.ins().load(types::I64, MemFlagsData::trusted(), tmp, i32::try_from(i * 8).unwrap_or(i32::MAX));
            let slot = self.builder.ins().iconst(types::I64, i);
            let _ = self.rt_checked("sal_rt_own_set_word", &[h, slot, word])?;
        }
        self.own_apply(&ty, tmp, OwnOp::Mark(h))?;
        Ok((h, ClifScalar::Handle))
    }

    /// The payload type `T` and box handle of an `unbox(o)` operand (a borrowed handle).
    // @sace-calls infer_type
    // @sace-calls own_borrow_scalar
    pub(crate) fn unbox_operand(&mut self, args: &[CallArg]) -> Result<(TypeExpr, Value), JitError> {
        let [arg] = args else { return self.err("`unbox` expects one argument") };
        let Some(inner) = self.infer_type(&arg.expr).and_then(|t| own_inner(&self.base_type(&t)).cloned()) else {
            return self.err("`unbox` of a value that is not an `Own<T>`");
        };
        let (h, _) = self.lower_scalar_expr_hint(&arg.expr, Some(ClifScalar::Handle))?;
        let h = self.own_borrow_scalar(&arg.expr, h)?;
        Ok((inner, h))
    }

    /// `unbox(o)` of a scalar payload. A nested `Own` payload is returned borrowed.
    // @sace-calls rt_checked
    // @sace-calls unbox_operand
    // @sace-calls word_to_scalar
    pub(crate) fn lower_unbox_scalar(&mut self, args: &[CallArg]) -> Result<(Value, ClifScalar), JitError> {
        let (inner, h) = self.unbox_operand(args)?;
        let JitType::Scalar(scalar) = jit_type_of(&inner, self.env.units, self.env.records, self.env.choices) else {
            return self.err(format!("`unbox` of aggregate `{inner}` used as a scalar"));
        };
        let slot = self.builder.ins().iconst(types::I64, 0);
        let word = self.rt_checked("sal_rt_own_get_word", &[h, slot])?;
        Ok((self.word_to_scalar(word, scalar), scalar))
    }

    /// `unbox(o)` of an aggregate payload, written into `dst` as a borrowed view (its nested
    /// boxes still belong to `o`; owning sinks clone them).
    // @sace-calls rt_checked
    // @sace-calls unbox_operand
    pub(crate) fn lower_unbox_into(&mut self, args: &[CallArg], target: &JitType, dst: Value) -> Result<(), JitError> {
        let (inner, h) = self.unbox_operand(args)?;
        let kind = jit_type_of(&inner, self.env.units, self.env.records, self.env.choices);
        if kind != *target {
            return self.err(format!("`unbox` yields {kind:?}, expected {target:?}"));
        }
        let words = self.agg_size(target) / 8;
        for i in 0..words {
            let slot = self.builder.ins().iconst(types::I64, i64::from(i));
            let word = self.rt_checked("sal_rt_own_get_word", &[h, slot])?;
            let off = i32::try_from(i * 8).unwrap_or(i32::MAX);
            self.builder.ins().store(MemFlagsData::trusted(), word, dst, off);
        }
        Ok(())
    }
}
