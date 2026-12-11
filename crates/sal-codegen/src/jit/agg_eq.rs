//! Structural `assertEq` for Cranelift JIT and AOT lowering.
//!
//! Both operands are evaluated exactly once, left to right. Records compare field by field,
//! fixed-size arrays element by element, and choices by tag and then by the payload fields of
//! the active variant only (inactive payload bytes are never read). `String` handles compare by
//! content through `sal_rt_str_eq`; identical handles of any kind are always equal.

use super::lower::FnLowerer;
use super::{ClifScalar, JitError, JitType, clif_type_of};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{BinOp, Expr};

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// `assertEq(a, b)` as an `i64` `0` / `1`; an untyped literal takes its sibling's type.
    // @sace-calls emit_agg_eq
    // @sace-calls emit_scalar_eq
    pub fn lower_assert_eq_value(&mut self, a: &Expr, b: &Expr) -> Result<Value, JitError> {
        if let Some(kind) = self.expr_aggregate_kind(a).or_else(|| self.expr_aggregate_kind(b)) {
            let size = self.agg_size(&kind);
            let (_, lhs) = self.alloc_record_slot(size);
            self.lower_agg_into(a, &kind, lhs)?;
            let (_, rhs) = self.alloc_record_slot(size);
            self.lower_agg_into(b, &kind, rhs)?;
            return self.emit_agg_eq(lhs, rhs, 0, &kind);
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
        self.emit_scalar_eq(l, r, lt)
    }

    /// Scalar equality as an `i64` `0` / `1` (`String` handles by content).
    // @sace-calls emit_scalar_binop
    fn emit_scalar_eq(&mut self, l: Value, r: Value, scalar: ClifScalar) -> Result<Value, JitError> {
        if scalar != ClifScalar::Handle {
            return Ok(self.emit_scalar_binop(BinOp::Eq, l, r, scalar)?.0);
        }
        let same = self.builder.ins().icmp(IntCC::Equal, l, r);
        let same = self.builder.ins().uextend(types::I64, same);
        let text = self.builtins.call_rt_i64(self.fn_name, "sal_rt_str_eq", &[l, r], self.builder, self.jit_module)?;
        Ok(self.builder.ins().bor(same, text))
    }

    /// Conjunction of `emit_agg_eq` over `(offset, kind)` parts at `base_off`.
    // @sace-calls emit_agg_eq
    fn emit_parts_eq(&mut self, a: Value, b: Value, base_off: i32, parts: &[(i32, JitType)]) -> Result<Value, JitError> {
        let mut acc = self.builder.ins().iconst(types::I64, 1);
        for (part_off, kind) in parts {
            let Some(off) = base_off.checked_add(*part_off) else {
                return self.err("`assertEq` operand offset overflow");
            };
            let eq = self.emit_agg_eq(a, b, off, kind)?;
            acc = self.builder.ins().band(acc, eq);
        }
        Ok(acc)
    }

    /// Structural equality of the values of type `kind` at `a + off` and `b + off`.
    // @sace-calls emit_parts_eq
    // @sace-calls emit_choice_eq
    fn emit_agg_eq(&mut self, a: Value, b: Value, off: i32, kind: &JitType) -> Result<Value, JitError> {
        let parts: Vec<(i32, JitType)> = match kind {
            JitType::Scalar(scalar) => {
                let ty = clif_type_of(*scalar);
                let l = self.builder.ins().load(ty, MemFlagsData::trusted(), a, off);
                let r = self.builder.ins().load(ty, MemFlagsData::trusted(), b, off);
                return self.emit_scalar_eq(l, r, *scalar);
            }
            JitType::Choice(choice_name) => return self.emit_choice_eq(a, b, off, choice_name),
            JitType::Array(elem, len) => {
                let stride = self.agg_size(elem);
                let mut parts = Vec::new();
                for idx in 0..*len {
                    let Some(at) = idx.checked_mul(stride).and_then(|o| i32::try_from(o).ok()) else {
                        return self.err("`assertEq` array element offset overflow");
                    };
                    parts.push((at, (**elem).clone()));
                }
                parts
            }
            JitType::Record(rec_name) => match self.env.records.get(rec_name) {
                Some(layout) => layout.field_offsets.values().map(|f| (f.offset, f.kind.clone())).collect(),
                None => return self.err(format!("unknown record `{rec_name}` in `assertEq`")),
            },
        };
        self.emit_parts_eq(a, b, off, &parts)
    }

    /// Equal tags, then (only for the active variant) equal payload fields.
    // @sace-calls emit_parts_eq
    fn emit_choice_eq(&mut self, a: Value, b: Value, off: i32, choice_name: &str) -> Result<Value, JitError> {
        let Some(layout) = self.env.choices.get(choice_name) else {
            return self.err(format!("unknown choice `{choice_name}` in `assertEq`"));
        };
        let variants: Vec<(i64, Vec<(i32, JitType)>)> = layout
            .variants
            .iter()
            .filter(|v| !v.fields.is_empty())
            .map(|v| (v.tag, v.fields.iter().map(|f| (f.offset, f.kind.clone())).collect()))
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
            let payload_eq = self.emit_parts_eq(a, b, off, &fields)?;
            self.builder.def_var(result, payload_eq);
            self.builder.ins().jump(next_block, &[]);
            self.builder.switch_to_block(next_block);
            self.builder.seal_block(next_block);
        }
        Ok(self.builder.use_var(result))
    }
}
