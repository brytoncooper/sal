//! AOT multi-statement `match` arm lowering (Int/Bool/Choice with nested Record/Choice payloads).

use super::AotError;
use super::layout::AotTypeKind;
use super::lower::{AotBinding, ObjectFnLowerer};
use crate::jit::{clif_type_of, copy_slot_bytes};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use sal_core::ast::{Expr, MatchArm, Pattern};

impl<'a, 'b, 'c> ObjectFnLowerer<'a, 'b, 'c> {
    pub fn resolve_aot_scrutinee(
        &mut self,
        scrutinee: &Expr,
    ) -> Result<(Value, Option<(String, Value)>), AotError> {
        if let Some((cname, ptr, off)) = self.resolve_choice_lvalue(scrutinee)? {
            let base = self.offset_ptr(ptr, off);
            let tag = self
                .builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), base, 0);
            return Ok((tag, Some((cname, base))));
        }
        if let Some(AotTypeKind::Choice(cname)) = self.expr_agg_kind(scrutinee) {
            let size = self.ctx.choices.get(&cname).map_or(8, |l| l.size_bytes);
            let (_, base) = self.alloc_stack_agg(size);
            self.emit_choice_into(scrutinee, &cname, base)?;
            let tag = self
                .builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), base, 0);
            return Ok((tag, Some((cname, base))));
        }
        let (val, _) = self.emit_scalar(scrutinee)?;
        Ok((val, None))
    }

    pub fn bind_aot_payload(
        &mut self,
        choice_name: &str,
        var_name: &str,
        bindings: &[String],
        base: Value,
    ) -> Result<(), AotError> {
        let Some(variant) = self
            .ctx
            .choices
            .get(choice_name)
            .and_then(|c| c.variants.iter().find(|v| v.name == var_name))
            .cloned()
        else {
            return self.fail(format!("unknown variant `{var_name}` in `{choice_name}`"));
        };
        if bindings.len() != variant.fields.len() {
            return self.fail(format!(
                "pattern `{var_name}` binds {} field(s), expected {}",
                bindings.len(),
                variant.fields.len()
            ));
        }
        for (bname, field) in bindings.iter().zip(variant.fields.iter()) {
            if bname == "_" {
                continue;
            }
            match &field.kind {
                AotTypeKind::Scalar(scalar) => {
                    let clif_ty = clif_type_of(*scalar);
                    let val = self
                        .builder
                        .ins()
                        .load(clif_ty, MemFlagsData::trusted(), base, field.offset);
                    let var = self.builder.declare_var(clif_ty);
                    self.builder.def_var(var, val);
                    self.bindings.insert(
                        bname.clone(),
                        AotBinding::Scalar {
                            var,
                            scalar: *scalar,
                        },
                    );
                }
                AotTypeKind::Record(rec_name) => {
                    let size = self.ctx.records.get(rec_name).map_or(8, |m| m.byte_size);
                    let (slot, dst) = self.alloc_stack_agg(size);
                    let src = self.offset_ptr(base, field.offset);
                    copy_slot_bytes(self.builder, src, dst, size);
                    self.bindings.insert(
                        bname.clone(),
                        AotBinding::RecordStack {
                            record: rec_name.clone(),
                            slot,
                        },
                    );
                }
                AotTypeKind::Choice(inner_choice) => {
                    let size = self.ctx.choices.get(inner_choice).map_or(8, |l| l.size_bytes);
                    let (slot, dst) = self.alloc_stack_agg(size);
                    let src = self.offset_ptr(base, field.offset);
                    copy_slot_bytes(self.builder, src, dst, size);
                    self.bindings.insert(
                        bname.clone(),
                        AotBinding::ChoiceStack {
                            choice: inner_choice.clone(),
                            slot,
                        },
                    );
                }
            }
        }
        Ok(())
    }

    pub fn emit_match(&mut self, scrutinee: &Expr, arms: &[MatchArm]) -> Result<(), AotError> {
        let (discr, choice_info) = self.resolve_aot_scrutinee(scrutinee)?;
        let discr_ty = self.builder.func.dfg.value_type(discr);
        let merge_blk = self.builder.create_block();
        let mut all_closed = true;
        let mut matched_uncond = false;

        for arm in arms {
            if matches!(arm.pattern, Pattern::Wildcard) {
                let arm_blk = self.builder.create_block();
                self.builder.ins().jump(arm_blk, &[]);
                let done = self.emit_block_branch(arm_blk, &arm.body, merge_blk)?;
                if !done {
                    all_closed = false;
                }
                matched_uncond = true;
                break;
            }
            let expected = match &arm.pattern {
                Pattern::Variant { name, .. } => {
                    let Some((ref cname, _)) = choice_info else {
                        return self.fail(format!("variant pattern `{name}` on non-choice scrutinee"));
                    };
                    let Some(v) = self
                        .ctx
                        .choices
                        .get(cname)
                        .and_then(|c| c.variants.iter().find(|v| v.name == *name))
                    else {
                        return self.fail(format!("unknown variant `{name}` for `{cname}`"));
                    };
                    v.tag
                }
                Pattern::Int(n) => *n as i64,
                Pattern::Bool(b) => i64::from(*b),
                Pattern::Wildcard => 0,
            };
            let exp_val = self.builder.ins().iconst(discr_ty, expected);
            let cmp = self.builder.ins().icmp(IntCC::Equal, discr, exp_val);
            let arm_blk = self.builder.create_block();
            let next_blk = self.builder.create_block();
            self.builder.ins().brif(cmp, arm_blk, &[], next_blk, &[]);
            self.builder.switch_to_block(arm_blk);
            self.builder.seal_block(arm_blk);
            let saved = self.bindings.clone();
            if let Pattern::Variant { name, bindings } = &arm.pattern
                && let Some((ref cname, base_ptr)) = choice_info
            {
                self.bind_aot_payload(cname, name, bindings, base_ptr)?;
            }
            self.block_closed = false;
            let body_res = self.emit_stmts(&arm.body);
            self.bindings = saved;
            body_res?;
            if !self.block_closed {
                self.builder.ins().jump(merge_blk, &[]);
                all_closed = false;
            }
            self.builder.switch_to_block(next_blk);
            self.builder.seal_block(next_blk);
        }

        if !matched_uncond {
            self.builder.ins().jump(merge_blk, &[]);
            all_closed = false;
        }
        if all_closed {
            self.builder.seal_block(merge_blk);
            self.block_closed = true;
        } else {
            self.builder.switch_to_block(merge_blk);
            self.builder.seal_block(merge_blk);
            self.block_closed = false;
        }
        Ok(())
    }
}
