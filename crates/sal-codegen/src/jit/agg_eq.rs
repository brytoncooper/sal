//! Structural `assertEq` for Cranelift JIT and AOT lowering.
//!
//! Both operands are evaluated exactly once, left to right; fresh `Own` / managed operands are
//! dropped at scope exit. Records compare field by field, fixed-size arrays element by element,
//! and choices by tag and then by the payload fields of the active variant only (inactive
//! payload bytes are never read). `String` handles compare by content through `sal_rt_str_eq`;
//! `Own<T>` boxes compare their payloads (identical or both-null handles are equal); `Slice<T>` /
//! `StrSlice` views compare length and elements, never their base pointers.

use super::choice::offset_ptr;
use super::lower::FnLowerer;
use super::slices::SLICE_RECORD;
use super::src_types::{own_inner, slice_elem};
use super::{ClifScalar, JitError, JitType, clif_type_of, jit_type_of};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{BinOp, Expr, TypeExpr};

/// Deepest `Own` nesting `assertEq` unrolls; recursive box types beyond it fail closed.
const MAX_OWN_DEPTH: u32 = 8;

/// One compared part: byte offset, lowering kind and (when known) source type.
type Part = (i32, JitType, Option<TypeExpr>);

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// `assertEq(a, b)` as an `i64` `0` / `1`; an untyped literal takes its sibling's type.
    // @sace-calls emit_agg_eq
    // @sace-calls emit_leaf_eq
    // @sace-calls infer_type
    // @sace-calls own_borrow_scalar
    // @sace-calls own_temp_agg
    pub fn lower_assert_eq_value(&mut self, a: &Expr, b: &Expr) -> Result<Value, JitError> {
        let src = self.infer_type(a).or_else(|| self.infer_type(b));
        if let Some(kind) = self.expr_aggregate_kind(a).or_else(|| self.expr_aggregate_kind(b)) {
            let lhs = self.own_temp_agg(a, &kind)?;
            let rhs = self.own_temp_agg(b, &kind)?;
            return self.emit_agg_eq(lhs, rhs, 0, &kind, src.as_ref(), 0);
        }
        let (l, lt, r, rt) = if a.is_untyped_numeric() && !b.is_untyped_numeric() {
            let (r, rt) = self.lower_scalar_expr(b)?;
            let (l, lt) = self.lower_scalar_expr_hint(a, Some(rt))?;
            (l, lt, r, rt)
        } else {
            let (l, lt) = self.lower_scalar_expr(a)?;
            let (r, rt) = self.lower_scalar_expr_hint(b, Some(lt))?;
            (l, lt, r, rt)
        };
        if clif_type_of(lt) != clif_type_of(rt) {
            return self.err(format!("`assertEq` operand type mismatch: {lt:?} vs {rt:?}"));
        }
        let (l, r) = (self.own_borrow_scalar(a, l)?, self.own_borrow_scalar(b, r)?);
        self.emit_leaf_eq(l, r, lt, src.as_ref(), 0)
    }

    /// Scalar equality as an `i64` `0` / `1` (`String` handles by content).
    // @sace-calls emit_scalar_binop
    pub(crate) fn emit_scalar_eq(&mut self, l: Value, r: Value, scalar: ClifScalar) -> Result<Value, JitError> {
        if scalar != ClifScalar::Handle {
            return Ok(self.emit_scalar_binop(BinOp::Eq, l, r, scalar)?.0);
        }
        let same = self.builder.ins().icmp(IntCC::Equal, l, r);
        let same = self.builder.ins().uextend(types::I64, same);
        let text = self.builtins.call_rt_i64(self.fn_name, "sal_rt_str_eq", &[l, r], self.builder, self.jit_module)?;
        Ok(self.builder.ins().bor(same, text))
    }

    /// Equality of scalars of source type `src`: `Own<T>` handles by payload, others by value.
    // @sace-calls base_type
    // @sace-calls emit_own_eq
    // @sace-calls emit_scalar_eq
    fn emit_leaf_eq(&mut self, l: Value, r: Value, scalar: ClifScalar, src: Option<&TypeExpr>, depth: u32) -> Result<Value, JitError> {
        match src.and_then(|t| own_inner(&self.base_type(t)).cloned()) {
            Some(inner) => self.emit_own_eq(l, r, &inner, depth),
            None => self.emit_scalar_eq(l, r, scalar),
        }
    }

    /// Payload equality of boxes `l` and `r` holding `inner` (only read when both are non-null
    /// and distinct; identical handles are equal, a null and a live box are not).
    // @sace-calls emit_agg_eq
    // @sace-calls emit_leaf_eq
    // @sace-calls rt_checked
    // @sace-calls word_to_scalar
    fn emit_own_eq(&mut self, l: Value, r: Value, inner: &TypeExpr, depth: u32) -> Result<Value, JitError> {
        if depth >= MAX_OWN_DEPTH {
            return self.err(format!("`assertEq` on `Own<{inner}>` nests boxes deeper than {MAX_OWN_DEPTH} levels; compare with `==`"));
        }
        let result = self.builder.declare_var(types::I64);
        let same = self.builder.ins().icmp(IntCC::Equal, l, r);
        let same = self.builder.ins().uextend(types::I64, same);
        self.builder.def_var(result, same);
        let (live_l, live_r) = (self.builder.ins().icmp_imm_s(IntCC::NotEqual, l, 0), self.builder.ins().icmp_imm_s(IntCC::NotEqual, r, 0));
        let differ = self.builder.ins().icmp(IntCC::NotEqual, l, r);
        let both = self.builder.ins().band(live_l, live_r);
        let compare = self.builder.ins().band(both, differ);
        let (cmp_block, done) = (self.builder.create_block(), self.builder.create_block());
        self.builder.ins().brif(compare, cmp_block, &[], done, &[]);
        self.builder.switch_to_block(cmp_block);
        self.builder.seal_block(cmp_block);
        let eq = match jit_type_of(inner, self.env.units, self.env.records, self.env.choices) {
            JitType::Scalar(scalar) => {
                let slot = self.builder.ins().iconst(types::I64, 0);
                let (wl, wr) = (self.rt_checked("sal_rt_own_get_word", &[l, slot])?, self.rt_checked("sal_rt_own_get_word", &[r, slot])?);
                let (vl, vr) = (self.word_to_scalar(wl, scalar), self.word_to_scalar(wr, scalar));
                self.emit_leaf_eq(vl, vr, scalar, Some(inner), depth + 1)?
            }
            kind => {
                let words = self.agg_size(&kind) / 8;
                let ((_, ta), (_, tb)) = (self.alloc_record_slot(words * 8), self.alloc_record_slot(words * 8));
                for i in 0..words {
                    let slot = self.builder.ins().iconst(types::I64, i64::from(i));
                    let off = i32::try_from(i * 8).unwrap_or(i32::MAX);
                    for (h, dst) in [(l, ta), (r, tb)] {
                        let word = self.rt_checked("sal_rt_own_get_word", &[h, slot])?;
                        self.builder.ins().store(MemFlagsData::trusted(), word, dst, off);
                    }
                }
                self.emit_agg_eq(ta, tb, 0, &kind, Some(inner), depth + 1)?
            }
        };
        self.builder.def_var(result, eq);
        self.builder.ins().jump(done, &[]);
        self.builder.switch_to_block(done);
        self.builder.seal_block(done);
        Ok(self.builder.use_var(result))
    }

    /// Conjunction of `emit_agg_eq` over `parts` at `base_off`.
    // @sace-calls emit_agg_eq
    fn emit_parts_eq(&mut self, a: Value, b: Value, base_off: i32, parts: &[Part], depth: u32) -> Result<Value, JitError> {
        let mut acc = self.builder.ins().iconst(types::I64, 1);
        for (part_off, kind, src) in parts {
            let Some(off) = base_off.checked_add(*part_off) else {
                return self.err("`assertEq` operand offset overflow");
            };
            let eq = self.emit_agg_eq(a, b, off, kind, src.as_ref(), depth)?;
            acc = self.builder.ins().band(acc, eq);
        }
        Ok(acc)
    }

    /// Structural equality of the values of type `kind` (source type `src`) at `a + off` and
    /// `b + off`.
    // @sace-calls base_type
    // @sace-calls emit_choice_eq
    // @sace-calls emit_leaf_eq
    // @sace-calls emit_parts_eq
    // @sace-calls emit_view_eq
    fn emit_agg_eq(&mut self, a: Value, b: Value, off: i32, kind: &JitType, src: Option<&TypeExpr>, depth: u32) -> Result<Value, JitError> {
        let src = src.map(|t| self.base_type(t));
        let parts: Vec<Part> = match kind {
            JitType::Scalar(scalar) => {
                let ty = clif_type_of(*scalar);
                let l = self.builder.ins().load(ty, MemFlagsData::trusted(), a, off);
                let r = self.builder.ins().load(ty, MemFlagsData::trusted(), b, off);
                return self.emit_leaf_eq(l, r, *scalar, src.as_ref(), depth);
            }
            JitType::Choice(choice_name) => return self.emit_choice_eq(a, b, off, choice_name, depth),
            JitType::Record(rec_name) if rec_name == SLICE_RECORD => return self.emit_view_eq(a, b, off, src.as_ref()),
            JitType::Array(elem, len) => {
                let elem_src = match &src {
                    Some(TypeExpr::Array { elem, .. }) => Some((**elem).clone()),
                    _ => None,
                };
                let stride = self.agg_size(elem);
                let mut parts = Vec::new();
                for idx in 0..*len {
                    let Some(at) = idx.checked_mul(stride).and_then(|o| i32::try_from(o).ok()) else {
                        return self.err("`assertEq` array element offset overflow");
                    };
                    parts.push((at, (**elem).clone(), elem_src.clone()));
                }
                parts
            }
            JitType::Record(rec_name) => match self.env.records.get(rec_name) {
                Some(layout) => {
                    let decl = self.env.record_decls.get(rec_name);
                    let field_ty = |name: &str| decl.and_then(|d| d.fields.iter().find(|f| f.name == name)).map(|f| f.ty.clone());
                    layout.field_offsets.iter().map(|(name, f)| (f.offset, f.kind.clone(), field_ty(name))).collect()
                }
                None => return self.err(format!("unknown record `{rec_name}` in `assertEq`")),
            },
        };
        self.emit_parts_eq(a, b, off, &parts, depth)
    }

    /// Length-and-content equality of the views at `a + off` and `b + off`.
    // @sace-calls lower_slice_eq
    // @sace-calls lower_str_view_eq
    fn emit_view_eq(&mut self, a: Value, b: Value, off: i32, src: Option<&TypeExpr>) -> Result<Value, JitError> {
        let (pa, pb) = (offset_ptr(self.builder, a, off), offset_ptr(self.builder, b, off));
        match (src, src.and_then(slice_elem).cloned()) {
            (_, Some(elem)) => self.lower_slice_eq(pa, pb, &elem),
            (Some(TypeExpr::Named(n)), None) if n == "StrSlice" => self.lower_str_view_eq(pa, pb),
            _ => self.err("`assertEq` on a view of unknown element type"),
        }
    }

    /// Equal tags, then (only for the active variant) equal payload fields.
    // @sace-calls emit_parts_eq
    fn emit_choice_eq(&mut self, a: Value, b: Value, off: i32, choice_name: &str, depth: u32) -> Result<Value, JitError> {
        let Some(layout) = self.env.choices.get(choice_name) else {
            return self.err(format!("unknown choice `{choice_name}` in `assertEq`"));
        };
        let decl = self.env.choice_decls.get(choice_name);
        let variants: Vec<(i64, Vec<Part>)> = layout
            .variants
            .iter()
            .filter(|v| !v.fields.is_empty())
            .map(|v| {
                let vdecl = decl.and_then(|d| d.variants.iter().find(|dv| dv.name == v.name));
                let field_ty = |name: &str| vdecl.and_then(|d| d.fields.iter().find(|f| f.name == name)).map(|f| f.ty.clone());
                (v.tag, v.fields.iter().map(|f| (f.offset, f.kind.clone(), field_ty(&f.name))).collect())
            })
            .collect();
        let tag_a = self.builder.ins().load(types::I64, MemFlagsData::trusted(), a, off);
        let tag_b = self.builder.ins().load(types::I64, MemFlagsData::trusted(), b, off);
        let same_tag = self.builder.ins().icmp(IntCC::Equal, tag_a, tag_b);
        let same_tag = self.builder.ins().uextend(types::I64, same_tag);
        let result = self.builder.declare_var(types::I64);
        self.builder.def_var(result, same_tag);
        for (tag, fields) in variants {
            let (cmp_block, next_block) = (self.builder.create_block(), self.builder.create_block());
            let is_tag = self.builder.ins().icmp_imm_s(IntCC::Equal, tag_a, tag);
            let so_far = self.builder.use_var(result);
            let so_far = self.builder.ins().icmp_imm_s(IntCC::NotEqual, so_far, 0);
            let compare = self.builder.ins().band(is_tag, so_far);
            self.builder.ins().brif(compare, cmp_block, &[], next_block, &[]);
            self.builder.switch_to_block(cmp_block);
            self.builder.seal_block(cmp_block);
            let payload_eq = self.emit_parts_eq(a, b, off, &fields, depth)?;
            self.builder.def_var(result, payload_eq);
            self.builder.ins().jump(next_block, &[]);
            self.builder.switch_to_block(next_block);
            self.builder.seal_block(next_block);
        }
        Ok(self.builder.use_var(result))
    }
}
