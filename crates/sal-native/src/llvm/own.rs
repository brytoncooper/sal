//! `Own<T>` boxes in LLVM IR over the `sal_rt_own_*` runtime: packing a value into a fresh box
//! word by word, peeking / consuming `unbox`, deep clones, and drops.
//!
//! A `T` occupies `word_count(T)` 64-bit words (its in-memory layout zero-padded to whole
//! words; scalars are one extended / bit-cast word). Aggregates are staged through a zeroed
//! padded buffer, so a box never reads or writes past the value's exact `size_of(T)` bytes. Every inline `Own` slot of a value is visited by
//! [`FnEmitter::walk_own`] — records field by field, arrays element by element, and choices
//! only through the *active* variant — so a box marks exactly the slots holding child handles
//! (a `None` payload is never marked; zero child handles are skipped by the runtime).

use super::LlvmError;
use super::func::FnEmitter;
use sal_mir::mir::{MirExpr, MirExprKind, MirPlace, MirType, TRAP_OVERFLOW};
use sal_core::numeric::IntWidth;

const I64: MirType = MirType::Int(IntWidth::Int64);

/// What [`FnEmitter::walk_own`] does with each inline `Own` slot.
#[derive(Debug, Clone, Copy)]
enum OwnVisit<'h> {
    /// Free the child tree and zero the slot.
    Drop,
    /// Replace the handle by a deep copy.
    Clone,
    /// Mark the slot's word as a child of box `0`.
    Mark(&'h str),
    /// Detach the child from box `0` into the slot.
    Detach(&'h str),
}

/// `word + k` as an `i64` operand text (folded when `word` is a constant).
fn word_plus(e: &mut FnEmitter<'_>, word: &str, k: u32) -> String {
    match word.parse::<i64>() {
        Ok(w) => (w + i64::from(k)).to_string(),
        Err(_) if k == 0 => word.to_string(),
        Err(_) => e.assign(&format!("add i64 {word}, {k}")),
    }
}

impl FnEmitter<'_> {
    /// `for i in 0..n { body(i) }` over an `i64` counter (`n` is an operand text).
    pub(super) fn counted_loop(&mut self, n: &str, mut body: impl FnMut(&mut Self, &str)) {
        let slot = self.alloca(&I64);
        self.store(&I64, "0", &slot);
        let (head, step, exit) = (self.label("loop_head"), self.label("loop_body"), self.label("loop_exit"));
        self.emit(&format!("br label %{head}"));
        self.start_block(&head);
        let i = self.load(&I64, &slot);
        let more = self.assign(&format!("icmp slt i64 {i}, {n}"));
        self.emit(&format!("br i1 {more}, label %{step}, label %{exit}"));
        self.start_block(&step);
        body(self, &i);
        let next = self.assign(&format!("add nsw i64 {i}, 1"));
        self.store(&I64, &next, &slot);
        self.emit(&format!("br label %{head}"));
        self.start_block(&exit);
    }

    // @sace-calls word_plus
    // @sace-calls visit_own_slot
    // @sace-calls counted_loop
    // @sace-calls ll_load_tag
    /// Apply `op` to every inline `Own` slot of the `ty` value at `addr`, whose first word is
    /// word `word` of its box.
    fn walk_own(&mut self, ty: &MirType, addr: &str, word: &str, op: OwnVisit<'_>) {
        let mir = self.mir;
        match ty {
            MirType::Own(_) => self.visit_own_slot(addr, word, op),
            MirType::Record(n) => {
                for f in mir.records.get(n).into_iter().flat_map(|r| &r.fields).filter(|f| mir.needs_drop(&f.ty)) {
                    let at = self.gep(addr, f.offset);
                    let w = word_plus(self, word, f.offset / 8);
                    self.walk_own(&f.ty, &at, &w, op);
                }
            }
            MirType::Choice(n) => {
                let owning = mir.choices.get(n).into_iter().flat_map(|c| &c.variants);
                let owning: Vec<_> = owning.filter(|v| v.fields.iter().any(|f| mir.needs_drop(&f.ty))).collect();
                if owning.is_empty() {
                    return;
                }
                let tag = self.ll_load_tag(ty, addr);
                for v in owning {
                    let hit = self.assign(&format!("icmp eq i64 {tag}, {}", v.tag));
                    let (yes, next) = (self.label("own_arm"), self.label("own_next"));
                    self.emit(&format!("br i1 {hit}, label %{yes}, label %{next}"));
                    self.start_block(&yes);
                    for f in v.fields.iter().filter(|f| mir.needs_drop(&f.ty)) {
                        let at = self.gep(addr, f.offset);
                        let w = word_plus(self, word, f.offset / 8);
                        self.walk_own(&f.ty, &at, &w, op);
                    }
                    self.emit(&format!("br label %{next}"));
                    self.start_block(&next);
                }
            }
            MirType::Array(elem, len) if mir.needs_drop(elem) => {
                let stride = mir.size_of(elem);
                self.counted_loop(&len.to_string(), |e, i| {
                    let at = e.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {addr}, i64 {i}"));
                    let off = e.assign(&format!("mul nuw nsw i64 {i}, {}", stride / 8));
                    let w = e.assign(&format!("add nuw nsw i64 {off}, {word}"));
                    e.walk_own(elem, &at, &w, op);
                });
            }
            _ => {}
        }
    }

    fn visit_own_slot(&mut self, addr: &str, word: &str, op: OwnVisit<'_>) {
        match op {
            OwnVisit::Drop => {
                let h = self.load(&I64, addr);
                self.rt_call("i64", "sal_rt_own_drop", &[("i64", h)]);
                self.store(&I64, "0", addr);
            }
            OwnVisit::Clone => {
                let h = self.load(&I64, addr);
                let copy = self.rt_call("i64", "sal_rt_own_clone", &[("i64", h)]);
                self.store(&I64, &copy, addr);
            }
            OwnVisit::Mark(owner) => {
                self.rt_call("i64", "sal_rt_own_mark_child", &[("i64", owner.to_string()), ("i64", word.to_string())]);
            }
            OwnVisit::Detach(owner) => {
                let child = self.rt_call("i64", "sal_rt_own_take_child", &[("i64", owner.to_string()), ("i64", word.to_string())]);
                self.store(&I64, &child, addr);
            }
        }
    }

    // @sace-calls walk_own
    /// `Drop(place)`: free every box the value at `place` owns, zeroing each slot.
    pub(super) fn emit_drop(&mut self, place: &MirPlace) -> Result<(), LlvmError> {
        let (addr, ty) = self.place_addr(place)?;
        self.walk_own(&ty, &addr, "0", OwnVisit::Drop);
        Ok(())
    }

    // @sace-calls counted_loop
    // @sace-calls walk_own
    // @sace-calls ll_byte_slot
    // @sace-calls ll_zero_bytes
    /// `own(v)`: evaluate `v`, allocate a `word_count` box, store every word, mark children.
    pub(super) fn own_new(&mut self, inner: &MirExpr) -> Result<String, LlvmError> {
        let mir = self.mir;
        let ty = &inner.ty;
        let words = mir.word_count(ty);
        let staged = if ty.is_aggregate() {
            let tmp = self.ll_byte_slot(words * 8);
            self.ll_zero_bytes(&tmp, words * 8, 8);
            self.agg_into(inner, &tmp)?;
            tmp
        } else {
            let v = self.scalar(inner)?;
            self.widen_i64(&v, ty)
        };
        let h = self.rt_call("i64", "sal_rt_own_new", &[("i64", words.to_string())]);
        let failed = self.assign(&format!("icmp eq i64 {h}, 0"));
        self.trap_if(&failed, TRAP_OVERFLOW);
        if ty.is_aggregate() {
            self.counted_loop(&words.to_string(), |e, i| {
                let at = e.assign(&format!("getelementptr inbounds [8 x i8], ptr {staged}, i64 {i}"));
                let w = e.load(&I64, &at);
                e.rt_call("i64", "sal_rt_own_set_word", &[("i64", h.clone()), ("i64", i.to_string()), ("i64", w)]);
            });
            self.walk_own(ty, &staged, "0", OwnVisit::Mark(&h));
        } else {
            self.rt_call("i64", "sal_rt_own_set_word", &[("i64", h.clone()), ("i64", "0".to_string()), ("i64", staged)]);
            if matches!(ty, MirType::Own(_)) {
                self.rt_call("i64", "sal_rt_own_mark_child", &[("i64", h.clone()), ("i64", "0".to_string())]);
            }
        }
        self.check_rt_error();
        Ok(h)
    }

    // @sace-calls counted_loop
    // @sace-calls walk_own
    // @sace-calls ll_byte_slot
    // @sace-calls ll_memcpy_bytes
    /// `unbox(b)` into `dst` (aggregate `T`): copy every word (through a padded buffer unless
    /// `T` is whole 8-aligned words); a consumed box (`take`) hands its children over to `dst`
    /// and is freed.
    fn unbox_into(&mut self, boxed: &MirExpr, take: bool, ty: &MirType, dst: &str) -> Result<(), LlvmError> {
        let h = self.scalar(boxed)?;
        let mir = self.mir;
        let (words, size, align) = (mir.word_count(ty), mir.size_of(ty), mir.align_of(ty));
        let direct = size == words * 8 && align == 8;
        let buf = if direct { dst.to_string() } else { self.ll_byte_slot(words * 8) };
        self.counted_loop(&words.to_string(), |e, i| {
            let w = e.rt_call("i64", "sal_rt_own_get_word", &[("i64", h.clone()), ("i64", i.to_string())]);
            let at = e.assign(&format!("getelementptr inbounds [8 x i8], ptr {buf}, i64 {i}"));
            e.store(&I64, &w, &at);
        });
        self.check_rt_error();
        if !direct {
            self.ll_memcpy_bytes(dst, &buf, size, align);
        }
        if take {
            self.walk_own(ty, dst, "0", OwnVisit::Detach(&h));
            self.check_rt_error();
            self.rt_call("i64", "sal_rt_own_drop", &[("i64", h)]);
        }
        Ok(())
    }

    /// Scalar `own` / `unbox` / deep clone of an `Own<Own<..>>`.
    pub(super) fn own_scalar(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        match &e.kind {
            MirExprKind::OwnNew(inner) => self.own_new(inner),
            MirExprKind::Unbox { boxed, take } => {
                let h = self.scalar(boxed)?;
                let child = *take && matches!(e.ty, MirType::Own(_));
                let w = if child {
                    self.rt_call("i64", "sal_rt_own_take_child", &[("i64", h.clone()), ("i64", "0".to_string())])
                } else {
                    self.rt_call("i64", "sal_rt_own_get_word", &[("i64", h.clone()), ("i64", "0".to_string())])
                };
                self.check_rt_error();
                if *take {
                    self.rt_call("i64", "sal_rt_own_drop", &[("i64", h)]);
                }
                Ok(self.narrow_i64(&w, &e.ty))
            }
            MirExprKind::DeepClone(inner) => {
                let h = self.scalar(inner)?;
                let copy = self.rt_call("i64", "sal_rt_own_clone", &[("i64", h)]);
                self.check_rt_error();
                Ok(copy)
            }
            _ => self.err("expected an `Own` operation"),
        }
    }

    // @sace-calls unbox_into
    // @sace-calls walk_own
    /// Aggregate `unbox` / deep clone into `dst`.
    pub(super) fn own_agg_into(&mut self, e: &MirExpr, dst: &str) -> Result<(), LlvmError> {
        match &e.kind {
            MirExprKind::Unbox { boxed, take } => self.unbox_into(boxed, *take, &e.ty, dst),
            MirExprKind::DeepClone(inner) => {
                self.agg_into(inner, dst)?;
                self.walk_own(&e.ty, dst, "0", OwnVisit::Clone);
                self.check_rt_error();
                Ok(())
            }
            _ => self.err("expected an aggregate `Own` operation"),
        }
    }
}
