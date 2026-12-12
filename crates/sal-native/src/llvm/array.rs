//! Fixed-size arrays in LLVM IR: inline element slots (stride `size_of(elem)`), bounds-checked
//! element addresses, array literals, `arraySet`, zero-initialized aggregates, and frame-scoped
//! `Decimal128` survival for decimal arrays.
//!
//! Indices are `Int64`, `Int32` (sign-extended) or `UInt32` (zero-extended) and widened to
//! `i64`; one unsigned `icmp uge i64 idx, len` then traps (`TRAP_OVERFLOW`) on both negative
//! and `>= len` indices before the `getelementptr inbounds`.

use super::LlvmError;
use super::func::FnEmitter;
use sal_mir::mir::{MirExpr, MirExprKind, MirPlace, MirType, TRAP_OVERFLOW};
use sal_core::numeric::IntWidth;

/// Array literals with at least this many identical literal / local slots (`[v; N]` lowers to
/// one) fill through a single `memset` (all-zero bits) or IR loop, not a store per slot.
const UNIFORM_FILL_MIN: usize = 4;

/// The one literal or local every slot of `elems` repeats, if it is long enough to fill.
fn ll_uniform_slot(elems: &[MirExpr]) -> Option<&MirExpr> {
    let (first, rest) = elems.split_first()?;
    let atom = matches!(
        first.kind,
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero | MirExprKind::Local(_)
    );
    (atom && elems.len() >= UNIFORM_FILL_MIN && rest.iter().all(|e| e == first)).then_some(first)
}

/// `e` is all-zero bits (`0`, `false`, `+0.0` or `Zero`).
fn ll_zero_bits(e: &MirExpr) -> bool {
    match e.kind {
        MirExprKind::Int(v) => v == 0,
        MirExprKind::Bool(b) => !b,
        MirExprKind::Float(f) => f.to_bits() == 0,
        MirExprKind::Zero => true,
        _ => false,
    }
}

impl FnEmitter<'_> {
    // @sace-calls expr_range
    /// Bounds-checked address of element `index` (the lowered `index_expr`) in the array at
    /// `base`. The check is skipped when the range analysis proves `0 <= index < len` (a
    /// mask `x & 31`, a remainder of a non-negative value, a shifted or `for`-bounded index).
    pub(super) fn elem_addr(&mut self, base: &str, arr_ty: &MirType, index: &str, index_expr: &MirExpr) -> Result<String, LlvmError> {
        let MirType::Array(elem, len) = arr_ty else {
            return self.err(format!("element access on non-array {arr_ty:?}"));
        };
        let idx = self.widen_i64(index, &index_expr.ty);
        let len_i = i128::try_from(*len).unwrap_or(i128::MAX);
        if !self.expr_range(index_expr).is_some_and(|r| r.lo >= 0 && r.hi < len_i) {
            let oob = self.assign(&format!("icmp uge i64 {idx}, {len}"));
            self.trap_if(&oob, TRAP_OVERFLOW);
        }
        let stride = self.mir.size_of(elem);
        Ok(self.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {base}, i64 {idx}")))
    }

    // @sace-calls elem_addr
    /// Address of `array[index]` (array first, then index, then the bounds check).
    pub(super) fn array_get_addr(&mut self, array: &MirExpr, index: &MirExpr) -> Result<String, LlvmError> {
        let base = self.agg_ptr(array)?;
        let i = self.scalar(index)?;
        self.elem_addr(&base, &array.ty, &i, index)
    }

    // @sace-calls elem_addr
    /// `arraySet(edit place, index, value)`: index, then value, then bounds check and store.
    pub(super) fn emit_array_set(&mut self, place: &MirPlace, index: &MirExpr, value: &MirExpr) -> Result<(), LlvmError> {
        let MirType::Array(elem, _) = &place.ty else {
            return self.err(format!("`arraySet` on non-array {:?}", place.ty));
        };
        let i = self.scalar(index)?;
        let staged = if elem.is_aggregate() {
            let tmp = self.alloca(elem);
            self.agg_into(value, &tmp)?;
            tmp
        } else {
            self.scalar(value)?
        };
        let (base, ty) = self.place_addr(place)?;
        let at = self.elem_addr(&base, &ty, &i, index)?;
        if elem.is_aggregate() {
            self.memcpy(&at, &staged, elem);
        } else {
            self.store(elem, &staged, &at);
        }
        Ok(())
    }

    /// Materialize `[e0, e1, ...]` (of type `arr_ty`) element by element into `dst`.
    // @sace-calls ll_uniform_slot
    // @sace-calls ll_zero_bits
    // @sace-calls fill_array
    pub(super) fn array_lit_into(&mut self, elems: &[MirExpr], arr_ty: &MirType, dst: &str) -> Result<(), LlvmError> {
        let MirType::Array(elem, _) = arr_ty else {
            return self.err(format!("array literal typed as {arr_ty:?}"));
        };
        if let Some(slot) = ll_uniform_slot(elems) {
            if ll_zero_bits(slot) {
                self.zero_into(dst, arr_ty);
                return Ok(());
            }
            return self.fill_array(slot, elem, elems.len(), dst);
        }
        let stride = self.mir.size_of(elem);
        let mut offset = 0u32;
        for e in elems {
            let at = self.gep(dst, offset);
            self.store_value(elem, e, &at)?;
            offset = offset.saturating_add(stride);
        }
        Ok(())
    }

    /// Store the literal / local `value` into each of the `len` slots at `dst` (an IR loop the
    /// optimizer turns into a splat or vector stores).
    fn fill_array(&mut self, value: &MirExpr, elem: &MirType, len: usize, dst: &str) -> Result<(), LlvmError> {
        let idx_ty = MirType::Int(IntWidth::Int64);
        let slot = self.alloca(&idx_ty);
        self.store(&idx_ty, "0", &slot);
        let (head, body, exit) = (self.label("fillarr"), self.label("fillelem"), self.label("filledarr"));
        self.emit(&format!("br label %{head}"));
        self.start_block(&head);
        let i = self.load(&idx_ty, &slot);
        let more = self.assign(&format!("icmp ult i64 {i}, {len}"));
        self.emit(&format!("br i1 {more}, label %{body}, label %{exit}"));
        self.start_block(&body);
        let stride = self.mir.size_of(elem);
        let at = self.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {dst}, i64 {i}"));
        self.store_value(elem, value, &at)?;
        let next = self.assign(&format!("add nuw i64 {i}, 1"));
        self.store(&idx_ty, &next, &slot);
        self.emit(&format!("br label %{head}"));
        self.start_block(&exit);
        Ok(())
    }

    // @sace-calls ll_zero_bytes
    /// Zero the aggregate value of type `ty` at `dst` (its exact size and alignment).
    pub(super) fn zero_into(&mut self, dst: &str, ty: &MirType) {
        let (size, align) = (self.mir.size_of(ty), self.mir.align_of(ty));
        self.ll_zero_bytes(dst, size, align);
    }

    /// Zero `size` bytes at the `align`-aligned address `dst`.
    pub(super) fn ll_zero_bytes(&mut self, dst: &str, size: u32, align: u32) {
        self.st.declare("llvm.memset.p0.i64", "void", "ptr, i8, i64, i1");
        self.emit(&format!("call void @\"llvm.memset.p0.i64\"(ptr align {align} {dst}, i8 0, i64 {size}, i1 false)"));
    }

    // @sace-calls keep_decimals
    /// Keep every `Decimal128` handle inside the `len`-element array at `addr` (an IR loop).
    pub(super) fn keep_array_decimals(&mut self, addr: &str, elem: &MirType, len: usize) {
        let idx_ty = MirType::Int(IntWidth::Int64);
        let slot = self.alloca(&idx_ty);
        self.store(&idx_ty, "0", &slot);
        let (head, body, exit) = (self.label("keeparr"), self.label("keepelem"), self.label("keptarr"));
        self.emit(&format!("br label %{head}"));
        self.start_block(&head);
        let i = self.load(&idx_ty, &slot);
        let more = self.assign(&format!("icmp ult i64 {i}, {len}"));
        self.emit(&format!("br i1 {more}, label %{body}, label %{exit}"));
        self.start_block(&body);
        let stride = self.mir.size_of(elem);
        let at = self.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {addr}, i64 {i}"));
        self.keep_decimals(&at, elem);
        let next = self.assign(&format!("add nuw i64 {i}, 1"));
        self.store(&idx_ty, &next, &slot);
        self.emit(&format!("br label %{head}"));
        self.start_block(&exit);
    }
}
