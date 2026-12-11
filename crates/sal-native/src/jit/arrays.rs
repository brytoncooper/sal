//! Fixed-size arrays and raw aggregate memory in Cranelift IR: inline element slots (stride
//! `size_of(elem)`), bounds-checked element addresses, array literals, `arraySet`, word-wise
//! copies and zero fills, counted IR loops, and frame-scoped `Decimal128` survival.
//!
//! Indices are `Int64`, `Int32` (sign-extended) or `UInt32` (zero-extended) and widened to
//! `i64`; one unsigned `idx >= len` compare then traps (`TRAP_BOUNDS`) on both negative and
//! too-large indices, exactly like the LLVM backend.

use super::JitError;
use super::lower::FnLowerer;
use sal_mir::mir::{MirExpr, MirPlace, MirType, TRAP_BOUNDS};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::numeric::IntWidth;

/// Largest copy / fill (in bytes) emitted as straight-line word moves.
const UNROLL_BYTES: u32 = 256;

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// `for i in 0..n { body(i) }` over an `i64` counter `n`.
    pub fn for_each_index(&mut self, n: Value, mut body: impl FnMut(&mut Self, Value) -> Result<(), JitError>) -> Result<(), JitError> {
        let var = self.b.declare_var(types::I64);
        let zero = self.b.ins().iconst(types::I64, 0);
        self.b.def_var(var, zero);
        let (head, step, exit) = (self.b.create_block(), self.b.create_block(), self.b.create_block());
        self.b.ins().jump(head, &[]);
        self.b.switch_to_block(head);
        let i = self.b.use_var(var);
        let more = self.b.ins().icmp(IntCC::SignedLessThan, i, n);
        self.b.ins().brif(more, step, &[], exit, &[]);
        self.b.switch_to_block(step);
        body(self, i)?;
        let next = self.b.ins().iadd_imm_s(i, 1);
        self.b.def_var(var, next);
        self.b.ins().jump(head, &[]);
        self.b.switch_to_block(exit);
        Ok(())
    }

    /// `base + i * stride`.
    pub fn index_addr(&mut self, base: Value, i: Value, stride: u32) -> Value {
        let off = self.b.ins().imul_imm_s(i, i64::from(stride));
        let off = if self.env.ptr_ty == types::I64 { off } else { self.b.ins().ireduce(self.env.ptr_ty, off) };
        self.b.ins().iadd(base, off)
    }

    // @sace-calls index_addr
    // @sace-calls load_word
    // @sace-calls store
    // @sace-calls for_each_index
    /// Copy `size` bytes (a multiple of 8) from `src` to `dst`.
    pub fn copy_bytes(&mut self, src: Value, dst: Value, size: u32) {
        if size <= UNROLL_BYTES {
            for off in (0..size).step_by(8) {
                let off = i32::try_from(off).unwrap_or(i32::MAX);
                let w = self.load_word(src, off);
                self.store(w, dst, off);
            }
            return;
        }
        let n = self.b.ins().iconst(types::I64, i64::from(size / 8));
        let _ = self.for_each_index(n, |l, i| {
            let (s, d) = (l.index_addr(src, i, 8), l.index_addr(dst, i, 8));
            let w = l.load_word(s, 0);
            l.store(w, d, 0);
            Ok(())
        });
    }

    // @sace-calls for_each_index
    /// Zero `size` bytes (a multiple of 8) at `dst`.
    pub fn zero_bytes(&mut self, dst: Value, size: u32) {
        let zero = self.b.ins().iconst(types::I64, 0);
        if size <= UNROLL_BYTES {
            for off in (0..size).step_by(8) {
                self.store(zero, dst, i32::try_from(off).unwrap_or(i32::MAX));
            }
            return;
        }
        let n = self.b.ins().iconst(types::I64, i64::from(size / 8));
        let _ = self.for_each_index(n, |l, i| {
            let d = l.index_addr(dst, i, 8);
            l.store(zero, d, 0);
            Ok(())
        });
    }

    // @sace-calls load
    /// Copy one value of type `ty` from address `src` to address `dst`.
    pub fn copy_slot_value(&mut self, ty: &MirType, src: Value, dst: Value) {
        if ty.is_aggregate() {
            self.copy_bytes(src, dst, self.mir().size_of(ty));
        } else {
            let v = self.load(ty, src);
            self.store(v, dst, 0);
        }
    }

    // @sace-calls err
    // @sace-calls trap_if
    /// Bounds-checked address of element `index` (of type `index_ty`) in the array at `base`.
    pub fn checked_elem_ptr(&mut self, base: Value, arr_ty: &MirType, index: Value, index_ty: &MirType) -> Result<Value, JitError> {
        let MirType::Array(elem, len) = arr_ty else {
            return self.err(format!("element access on non-array {arr_ty:?}"));
        };
        let idx = self.widen_i64(index, index_ty);
        let len = i64::try_from(*len).unwrap_or(i64::MAX);
        let oob = self.b.ins().icmp_imm_s(IntCC::UnsignedGreaterThanOrEqual, idx, len);
        self.trap_if(oob, TRAP_BOUNDS);
        let stride = self.mir().size_of(elem);
        Ok(self.index_addr(base, idx, stride))
    }

    // @sace-calls scalar
    // @sace-calls checked_elem_ptr
    /// Address of `array[index]` (array first, then index, then the bounds check).
    pub fn array_elem_ptr(&mut self, array: &MirExpr, index: &MirExpr) -> Result<Value, JitError> {
        let base = self.agg_ptr(array)?;
        let i = self.scalar(index)?;
        self.checked_elem_ptr(base, &array.ty, i, &index.ty)
    }

    // @sace-calls write_agg
    // @sace-calls at
    // @sace-calls place_addr
    // @sace-calls temp
    // @sace-calls checked_elem_ptr
    /// `arraySet(edit place, index, value)`: index, then value, then bounds check and store.
    pub fn lower_array_set(&mut self, place: &MirPlace, index: &MirExpr, value: &MirExpr) -> Result<(), JitError> {
        let MirType::Array(elem, _) = &place.ty else {
            return self.err(format!("`arraySet` on non-array {:?}", place.ty));
        };
        let i = self.scalar(index)?;
        let staged = if elem.is_aggregate() {
            let tmp = self.temp(elem);
            self.write_agg(value, tmp)?;
            tmp
        } else {
            self.scalar(value)?
        };
        let (base, ty) = self.place_addr(place)?;
        let at = self.checked_elem_ptr(base, &ty, i, &index.ty)?;
        if elem.is_aggregate() {
            self.copy_bytes(staged, at, self.mir().size_of(elem));
        } else {
            self.store(staged, at, 0);
        }
        Ok(())
    }

    /// Materialize `[e0, e1, ...]` (of type `arr_ty`) element by element into `dst`.
    pub fn write_array_lit(&mut self, elems: &[MirExpr], arr_ty: &MirType, dst: Value) -> Result<(), JitError> {
        let MirType::Array(elem, _) = arr_ty else {
            return self.err(format!("array literal typed as {arr_ty:?}"));
        };
        let stride = self.mir().size_of(elem);
        let mut offset = 0u32;
        for e in elems {
            let at = self.at(dst, offset);
            self.store_value(elem, e, at)?;
            offset = offset.saturating_add(stride);
        }
        Ok(())
    }

    // @sace-calls addr
    // @sace-calls rt
    // @sace-calls for_each_index
    /// Mark every `Decimal128` handle stored at `addr` (a `ty` value) as surviving this frame.
    pub fn keep_frame_decimals(&mut self, addr: Value, ty: &MirType) -> Result<(), JitError> {
        let mir = self.mir();
        match ty {
            MirType::Decimal => {
                let h = self.load_word(addr, 0);
                self.rt("sal_rt_dec_keep", &[h])?;
            }
            MirType::Array(elem, len) if mir.contains_decimal(elem) => {
                let stride = mir.size_of(elem);
                let n = self.b.ins().iconst(types::I64, i64::try_from(*len).unwrap_or(i64::MAX));
                self.for_each_index(n, |l, i| {
                    let at = l.index_addr(addr, i, stride);
                    l.keep_frame_decimals(at, elem)
                })?;
            }
            MirType::Record(n) => {
                for field in mir.records.get(n).into_iter().flat_map(|r| &r.fields) {
                    if mir.contains_decimal(&field.ty) {
                        let at = self.at(addr, field.offset);
                        self.keep_frame_decimals(at, &field.ty)?;
                    }
                }
            }
            MirType::Choice(n) => {
                let variants = mir.choices.get(n).into_iter().flat_map(|c| &c.variants);
                let with_dec: Vec<_> = variants.filter(|v| v.fields.iter().any(|f| mir.contains_decimal(&f.ty))).collect();
                if with_dec.is_empty() {
                    return Ok(());
                }
                let tag = self.load(&MirType::Int(IntWidth::Int64), addr);
                for v in with_dec {
                    let hit = self.b.ins().icmp_imm_s(IntCC::Equal, tag, v.tag);
                    let (keep, next) = (self.b.create_block(), self.b.create_block());
                    self.b.ins().brif(hit, keep, &[], next, &[]);
                    self.b.switch_to_block(keep);
                    for field in v.fields.iter().filter(|f| mir.contains_decimal(&f.ty)) {
                        let at = self.at(addr, field.offset);
                        self.keep_frame_decimals(at, &field.ty)?;
                    }
                    self.b.ins().jump(next, &[]);
                    self.b.switch_to_block(next);
                }
            }
            _ => {}
        }
        Ok(())
    }
}
