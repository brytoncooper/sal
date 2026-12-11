use super::arrays::agg_local;
use super::control::BranchSink;
use super::lower::{FnLowerer, LocalSlot, SlotAddr};
use super::{JitError, JitType, clif_type_of, jit_type_of};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, TrapCode, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module as ClifModule;
use sal_core::ast::{CallArg, Expr, MatchArm, Pattern};

#[derive(Debug, Clone)]
pub struct VariantFieldLayout {
    pub name: String,
    pub offset: i32,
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

impl<'a, 'b, 'c, M: ClifModule> FnLowerer<'a, 'b, 'c, M> {
    /// Writes variant `var_idx` of `choice_name` (tag, then fields) into `base`. Each owned field
    /// stays guarded until its later siblings are lowered, so their early exit drops it.
    // @sace-calls own_guard_field
    // @sace-calls own_release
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
        let decl_fields = self
            .env
            .choice_decls
            .get(choice_name)
            .and_then(|c| c.variants.iter().find(|v| v.name == variant.name))
            .map(|v| v.fields.clone())
            .unwrap_or_default();
        let mut guards = Vec::new();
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
            self.store_field_value(&variant.name, &field.name, field.offset, &field.kind, arg, base)?;
            if idx + 1 < args.len()
                && let Some(decl) = decl_fields.iter().find(|d| d.name == field.name)
            {
                guards.extend(self.own_guard_field(&decl.ty, base, field.offset)?);
            }
        }
        self.own_release(&guards);
        Ok(())
    }

    pub fn lower_choice_into(
        &mut self,
        expr: &Expr,
        expected: &str,
        dst: Value,
    ) -> Result<(), JitError> {
        if self.lower_agg_common(expr, &JitType::Choice(expected.to_string()), dst)? {
            return Ok(());
        }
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
            Expr::Old { expr: inner, .. } => {
                if let Some(LocalSlot::Choice { choice_name, addr }) =
                    self.old_slots.get(&super::contracts::old_expr_key(expr)).cloned()
                {
                    if choice_name != expected {
                        return self.err(format!("expected `{expected}`, got `{choice_name}`"));
                    }
                    let src = self.record_addr_val(&addr);
                    let size = self.env.choices.get(&choice_name).map_or(8, |l| l.size_bytes);
                    copy_slot_bytes(self.builder, src, dst, size);
                    Ok(())
                } else if self.in_old_capture {
                    self.lower_choice_into(inner, expected, dst)
                } else {
                    self.err("`old(...)` is only valid inside `ensures` contracts")
                }
            }
            _ => self.err(format!("unsupported `{expected}` choice expression")),
        }
    }

    // @sace-calls own_temp_agg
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
            let base = self.own_temp_agg(scrutinee, &JitType::Choice(choice_name.clone()))?;
            let tag = self.builder.ins().load(types::I64, MemFlagsData::trusted(), base, 0);
            return Ok((tag, Some((choice_name, base))));
        }
        let (val, _) = self.lower_scalar_expr(scrutinee)?;
        Ok((val, None))
    }

    // @sace-calls note_local_type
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
        let field_types: Vec<Option<sal_core::ast::TypeExpr>> = variant
            .fields
            .iter()
            .map(|f| {
                let decl = self.env.choice_decls.get(choice_name)?.variants.iter().find(|v| v.name == var_name)?;
                decl.fields.iter().find(|d| d.name == f.name).map(|d| d.ty.clone())
            })
            .collect();
        for ((bname, field), src_ty) in bindings.iter().zip(variant.fields.iter()).zip(field_types) {
            if bname == "_" {
                continue;
            }
            self.note_local_type(bname, src_ty);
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
                kind => {
                    let size = self.agg_size(kind);
                    let (slot, dst) = self.alloc_record_slot(size);
                    let src = offset_ptr(self.builder, base, field.offset);
                    copy_slot_bytes(self.builder, src, dst, size);
                    self.locals.insert(bname.clone(), agg_local(kind.clone(), SlotAddr::Stack(slot)));
                }
            }
        }
        Ok(())
    }

    pub fn lower_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        sink: &mut BranchSink,
    ) -> Result<Option<Value>, JitError> {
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
                let saved = (self.locals.clone(), self.local_types.clone());
                self.terminated = false;
                self.lower_arm_body(&arm.body, merge_block, sink)?;
                if !self.terminated {
                    self.builder.ins().jump(merge_block, &[]);
                    all_terminated = false;
                }
                (self.locals, self.local_types) = saved;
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

            let saved = (self.locals.clone(), self.local_types.clone());
            if let Pattern::Variant { name, bindings } = &arm.pattern
                && let Some((ref cname, base_ptr)) = choice_info
            {
                self.bind_variant_payload(cname, name, bindings, base_ptr)?;
            }
            self.terminated = false;
            self.lower_arm_body(&arm.body, merge_block, sink)?;
            if !self.terminated {
                self.builder.ins().jump(merge_block, &[]);
                all_terminated = false;
            }
            (self.locals, self.local_types) = saved;
            self.builder.switch_to_block(next_block);
            self.builder.seal_block(next_block);
        }

        if !matched_unconditionally && sink.is_value() {
            // Exhaustive value `match`: no arm matching is unreachable.
            self.builder.ins().trap(TrapCode::HEAP_OUT_OF_BOUNDS);
        } else if !matched_unconditionally {
            self.builder.ins().jump(merge_block, &[]);
            all_terminated = false;
        }
        Ok(self.finish_branches(merge_block, all_terminated, sink))
    }
}
