use super::lower::{FnLowerer, LocalSlot, SlotAddr};
use super::{ClifScalar, JitError, JitType, clif_type_of, jit_type_of, scalar_of_type_expr};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use cranelift_frontend::FunctionBuilder;
use sal_core::ast::{CallArg, ChoiceDecl, Expr, MatchArm, Pattern, TypeExpr};
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub struct VariantFieldLayout {
    pub name: String,
    pub offset: i32,
    pub scalar: ClifScalar,
    pub(crate) kind: JitType,
}

#[derive(Debug, Clone)]
pub struct VariantLayout {
    pub name: String,
    pub tag: i64,
    pub fields: Vec<VariantFieldLayout>,
}

#[derive(Debug, Clone)]
pub struct ChoiceLayout {
    pub variants: Vec<VariantLayout>,
    pub size_bytes: u32,
}

impl ChoiceLayout {
    pub fn from_decl(decl: &ChoiceDecl, units: &BTreeMap<String, TypeExpr>) -> Self {
        let mut variants = Vec::with_capacity(decl.variants.len());
        let mut max_fields = 0usize;
        for (tag_idx, variant) in decl.variants.iter().enumerate() {
            max_fields = max_fields.max(variant.fields.len());
            let fields = variant
                .fields
                .iter()
                .enumerate()
                .map(|(field_idx, field)| {
                    let scalar = scalar_of_type_expr(&field.ty, units);
                    VariantFieldLayout {
                        name: field.name.clone(),
                        offset: ((field_idx + 1) as i32) * 8,
                        scalar,
                        kind: JitType::Scalar(scalar),
                    }
                })
                .collect();
            variants.push(VariantLayout {
                name: variant.name.clone(),
                tag: tag_idx as i64,
                fields,
            });
        }
        let size_bytes = ((1 + max_fields) as u32) * 8;
        Self { variants, size_bytes }
    }
}

pub fn offset_ptr(builder: &mut FunctionBuilder<'_>, ptr: Value, off: i32) -> Value {
    if off == 0 {
        ptr
    } else {
        builder.ins().iadd_imm_s(ptr, i64::from(off))
    }
}

pub fn copy_slot_bytes(
    builder: &mut FunctionBuilder<'_>,
    src: Value,
    dst: Value,
    size_bytes: u32,
) {
    let mut off = 0i32;
    while (off as u32) < size_bytes {
        let word = builder.ins().load(types::I64, MemFlagsData::trusted(), src, off);
        builder.ins().store(MemFlagsData::trusted(), word, dst, off);
        off += 8;
    }
}

impl<'a, 'b, 'c> FnLowerer<'a, 'b, 'c> {
    pub fn store_variant_fields(
        &mut self,
        choice_name: &str,
        var_idx: usize,
        args: &[CallArg],
        base: Value,
    ) -> Result<(), JitError> {
        let Some(variant) = self
            .env
            .choices
            .get(choice_name)
            .and_then(|c| c.variants.get(var_idx))
            .cloned()
        else {
            return self.err(format!("unknown variant #{var_idx} in `{choice_name}`"));
        };
        if args.len() != variant.fields.len() {
            return self.err(format!(
                "variant `{}` expects {} field(s), got {}",
                variant.name,
                variant.fields.len(),
                args.len()
            ));
        }
        let tag_val = self.builder.ins().iconst(types::I64, variant.tag);
        self.builder.ins().store(MemFlagsData::trusted(), tag_val, base, 0);
        for (idx, arg) in args.iter().enumerate() {
            let field = match arg.name.as_deref() {
                Some(fname) => match variant.fields.iter().find(|f| f.name == fname) {
                    Some(f) => f,
                    None => {
                        return self.err(format!(
                            "variant `{}` has no field `{fname}`",
                            variant.name
                        ));
                    }
                },
                None => match variant.fields.get(idx) {
                    Some(f) => f,
                    None => return self.err(format!("too many fields for `{}`", variant.name)),
                },
            };
            self.store_field_value(
                &variant.name,
                &field.name,
                field.offset,
                &field.kind,
                &arg.expr,
                base,
            )?;
        }
        Ok(())
    }

    pub fn lower_choice_into(
        &mut self,
        expr: &Expr,
        expected: &str,
        dst: Value,
    ) -> Result<(), JitError> {
        match expr {
            Expr::Var(vname, _) => {
                if let Some(LocalSlot::Choice { choice_name, addr }) =
                    self.locals.get(vname).cloned()
                {
                    if choice_name != expected {
                        return self.err(format!("expected `{expected}`, got `{choice_name}`"));
                    }
                    let src = self.record_addr_val(&addr);
                    let size = self.env.choices.get(&choice_name).map_or(8, |l| l.size_bytes);
                    copy_slot_bytes(self.builder, src, dst, size);
                    return Ok(());
                }
                if let Some((cname, var_idx)) = self.env.variants.get(vname).cloned() {
                    if cname != expected {
                        return self.err(format!("variant `{vname}` is `{cname}`, not `{expected}`"));
                    }
                    return self.store_variant_fields(&cname, var_idx, &[], dst);
                }
                self.err(format!("expected choice `{expected}`, got `{vname}`"))
            }
            Expr::Call { callee, args, .. } => {
                if let Some((cname, var_idx)) = self.env.variants.get(callee).cloned() {
                    if cname != expected {
                        return self
                            .err(format!("variant `{callee}` is `{cname}`, not `{expected}`"));
                    }
                    return self.store_variant_fields(&cname, var_idx, args, dst);
                }
                if let Some(&sig) = self.env.fn_sigs.get(callee) {
                    let ret =
                        jit_type_of(&sig.ret, self.env.units, self.env.records, self.env.choices);
                    if ret == JitType::Choice(expected.to_string()) {
                        let _ = self.lower_fn_call(callee, args, Some(dst))?;
                        return Ok(());
                    }
                }
                self.err(format!("expression does not produce choice `{expected}`"))
            }
            Expr::FieldAccess { base, field, .. } => {
                match self.resolve_field_place(base, field, true)? {
                    Some((ptr, off, JitType::Choice(choice_name))) if choice_name == expected => {
                        let src = offset_ptr(self.builder, ptr, off);
                        let size = self.env.choices.get(&choice_name).map_or(8, |l| l.size_bytes);
                        copy_slot_bytes(self.builder, src, dst, size);
                        Ok(())
                    }
                    _ => self.err(format!("field `.{field}` does not produce choice `{expected}`")),
                }
            }
            Expr::UnitWrap { expr: inner, .. } => self.lower_choice_into(inner, expected, dst),
            _ => self.err(format!("unsupported `{expected}` choice expression")),
        }
    }

    fn resolve_match_scrutinee(
        &mut self,
        scrutinee: &Expr,
    ) -> Result<(Value, Option<(String, Value)>), JitError> {
        if let Expr::Var(vname, _) = scrutinee
            && let Some(LocalSlot::Choice { choice_name, addr }) = self.locals.get(vname).cloned()
        {
            let base = self.record_addr_val(&addr);
            let tag = self.builder.ins().load(types::I64, MemFlagsData::trusted(), base, 0);
            return Ok((tag, Some((choice_name, base))));
        }
        if let Some(JitType::Choice(choice_name)) = self.expr_aggregate_kind(scrutinee) {
            let size = self.env.choices.get(&choice_name).map_or(8, |l| l.size_bytes);
            let (_, base) = self.alloc_record_slot(size);
            self.lower_choice_into(scrutinee, &choice_name, base)?;
            let tag = self.builder.ins().load(types::I64, MemFlagsData::trusted(), base, 0);
            return Ok((tag, Some((choice_name, base))));
        }
        let (val, _) = self.lower_scalar_expr(scrutinee)?;
        Ok((val, None))
    }

    fn bind_variant_payload(
        &mut self,
        choice_name: &str,
        var_name: &str,
        bindings: &[String],
        base: Value,
    ) -> Result<(), JitError> {
        let Some(variant) = self
            .env
            .choices
            .get(choice_name)
            .and_then(|c| c.variants.iter().find(|v| v.name == var_name))
            .cloned()
        else {
            return self.err(format!("unknown variant `{var_name}` in `{choice_name}`"));
        };
        if bindings.len() != variant.fields.len() {
            return self.err(format!(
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
                JitType::Scalar(scalar) => {
                    let clif_ty = clif_type_of(*scalar);
                    let val = self.builder.ins().load(
                        clif_ty,
                        MemFlagsData::trusted(),
                        base,
                        field.offset,
                    );
                    let var = self.builder.declare_var(clif_ty);
                    self.builder.def_var(var, val);
                    self.locals.insert(bname.clone(), LocalSlot::Scalar { var, ty: *scalar });
                }
                JitType::Record(rec_name) => {
                    let size = self.env.records.get(rec_name).map_or(8, |l| l.size_bytes);
                    let (slot, dst) = self.alloc_record_slot(size);
                    let src = offset_ptr(self.builder, base, field.offset);
                    copy_slot_bytes(self.builder, src, dst, size);
                    self.locals.insert(
                        bname.clone(),
                        LocalSlot::Record { rec_name: rec_name.clone(), addr: SlotAddr::Stack(slot) },
                    );
                }
                JitType::Choice(sub_choice) => {
                    let size = self.env.choices.get(sub_choice).map_or(8, |l| l.size_bytes);
                    let (slot, dst) = self.alloc_record_slot(size);
                    let src = offset_ptr(self.builder, base, field.offset);
                    copy_slot_bytes(self.builder, src, dst, size);
                    self.locals.insert(
                        bname.clone(),
                        LocalSlot::Choice {
                            choice_name: sub_choice.clone(),
                            addr: SlotAddr::Stack(slot),
                        },
                    );
                }
            }
        }
        Ok(())
    }

    pub fn lower_match(&mut self, scrutinee: &Expr, arms: &[MatchArm]) -> Result<(), JitError> {
        let (discr, choice_info) = self.resolve_match_scrutinee(scrutinee)?;
        let merge_block = self.builder.create_block();
        let mut all_terminated = true;
        let mut matched_unconditionally = false;

        for arm in arms {
            if matches!(arm.pattern, Pattern::Wildcard) {
                let arm_block = self.builder.create_block();
                self.builder.ins().jump(arm_block, &[]);
                self.builder.switch_to_block(arm_block);
                self.builder.seal_block(arm_block);
                let saved = self.locals.clone();
                self.terminated = false;
                self.lower_stmts(&arm.body)?;
                if !self.terminated {
                    self.builder.ins().jump(merge_block, &[]);
                    all_terminated = false;
                }
                self.locals = saved;
                matched_unconditionally = true;
                break;
            }

            let expected = match &arm.pattern {
                Pattern::Variant { name, .. } => {
                    let Some((ref cname, _)) = choice_info else {
                        return self.err(format!("variant pattern `{name}` on non-choice scrutinee"));
                    };
                    let Some(v) = self
                        .env
                        .choices
                        .get(cname)
                        .and_then(|c| c.variants.iter().find(|v| v.name == *name))
                    else {
                        return self.err(format!("unknown variant `{name}` for `{cname}`"));
                    };
                    v.tag
                }
                Pattern::Int(n) => *n as i64,
                Pattern::Bool(b) => i64::from(*b),
                Pattern::Wildcard => 0,
            };

            let discr_ty = self.builder.func.dfg.value_type(discr);
            let expected_val = self.builder.ins().iconst(discr_ty, expected);
            let cmp = self.builder.ins().icmp(IntCC::Equal, discr, expected_val);
            let arm_block = self.builder.create_block();
            let next_block = self.builder.create_block();
            self.builder.ins().brif(cmp, arm_block, &[], next_block, &[]);
            self.builder.switch_to_block(arm_block);
            self.builder.seal_block(arm_block);

            let saved = self.locals.clone();
            if let Pattern::Variant { name, bindings } = &arm.pattern
                && let Some((ref cname, base_ptr)) = choice_info
            {
                self.bind_variant_payload(cname, name, bindings, base_ptr)?;
            }
            self.terminated = false;
            self.lower_stmts(&arm.body)?;
            if !self.terminated {
                self.builder.ins().jump(merge_block, &[]);
                all_terminated = false;
            }
            self.locals = saved;
            self.builder.switch_to_block(next_block);
            self.builder.seal_block(next_block);
        }

        if !matched_unconditionally {
            self.builder.ins().jump(merge_block, &[]);
            all_terminated = false;
        }
        if all_terminated {
            self.builder.seal_block(merge_block);
            self.terminated = true;
        } else {
            self.builder.switch_to_block(merge_block);
            self.builder.seal_block(merge_block);
            self.terminated = false;
        }
        Ok(())
    }
}
