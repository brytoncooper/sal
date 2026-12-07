//! AOT nested record and tagged-choice initialization, argument lowering, and safe copy helpers.

use super::AotError;
use super::layout::AotTypeKind;
use super::lower::ObjectFnLowerer;
use crate::jit::{clif_type_of, copy_slot_bytes};
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use sal_core::ast::{CallArg, Expr, ParamMode};

impl<'a, 'b, 'c> ObjectFnLowerer<'a, 'b, 'c> {
    pub fn emit_field_into(
        &mut self,
        expr: &Expr,
        kind: &AotTypeKind,
        dst_ptr: Value,
        offset: i32,
        owner: &str,
        fname: &str,
    ) -> Result<(), AotError> {
        match kind {
            AotTypeKind::Scalar(fscalar) => {
                let (val, _) = self.emit_scalar_hint(expr, Some(*fscalar))?;
                let actual = self.builder.func.dfg.value_type(val);
                if actual != clif_type_of(*fscalar) {
                    return self.fail(format!(
                        "field `{owner}.{fname}` expects {fscalar:?}, got {actual}"
                    ));
                }
                self.builder
                    .ins()
                    .store(MemFlagsData::trusted(), val, dst_ptr, offset);
                Ok(())
            }
            AotTypeKind::Record(inner) => {
                let sub = self.offset_ptr(dst_ptr, offset);
                self.emit_record_into(expr, inner, sub)
            }
            AotTypeKind::Choice(inner) => {
                let sub = self.offset_ptr(dst_ptr, offset);
                self.emit_choice_into(expr, inner, sub)
            }
        }
    }

    pub fn write_record_init(
        &mut self,
        rec_name: &str,
        args: &[CallArg],
        dst_ptr: Value,
    ) -> Result<(), AotError> {
        let Some(fields) = self.ctx.records.get(rec_name).map(|m| m.fields.clone()) else {
            return self.fail(format!("unknown record `{rec_name}`"));
        };
        if args.len() != fields.len() {
            return self.fail(format!(
                "record `{rec_name}` expects {} field(s), got {}",
                fields.len(),
                args.len()
            ));
        }
        for (idx, arg) in args.iter().enumerate() {
            let fmeta = match arg.name.as_deref() {
                Some(n) => match fields.iter().find(|f| f.name == n) {
                    Some(f) => f,
                    None => return self.fail(format!("unknown field `{n}` on `{rec_name}`")),
                },
                None => match fields.get(idx) {
                    Some(f) => f,
                    None => {
                        return self.fail(format!("field index {idx} out of bounds for `{rec_name}`"));
                    }
                },
            };
            self.emit_field_into(&arg.expr, &fmeta.kind, dst_ptr, fmeta.offset, rec_name, &fmeta.name)?;
        }
        Ok(())
    }

    pub fn write_variant_init(
        &mut self,
        choice_name: &str,
        var_idx: usize,
        args: &[CallArg],
        dst: Value,
    ) -> Result<(), AotError> {
        let Some(variant) = self
            .ctx
            .choices
            .get(choice_name)
            .and_then(|c| c.variants.get(var_idx))
            .cloned()
        else {
            return self.fail(format!("unknown variant #{var_idx} in `{choice_name}`"));
        };
        if args.len() != variant.fields.len() {
            return self.fail(format!(
                "variant `{}` expects {} field(s), got {}",
                variant.name,
                variant.fields.len(),
                args.len()
            ));
        }
        let tag_val = self.builder.ins().iconst(types::I64, variant.tag);
        self.builder
            .ins()
            .store(MemFlagsData::trusted(), tag_val, dst, 0);
        for (idx, arg) in args.iter().enumerate() {
            let fmeta = match arg.name.as_deref() {
                Some(fname) => match variant.fields.iter().find(|f| f.name == fname) {
                    Some(f) => f,
                    None => {
                        return self.fail(format!("variant `{}` has no field `{fname}`", variant.name));
                    }
                },
                None => match variant.fields.get(idx) {
                    Some(f) => f,
                    None => return self.fail(format!("too many fields for `{}`", variant.name)),
                },
            };
            self.emit_field_into(&arg.expr, &fmeta.kind, dst, fmeta.offset, &variant.name, &fmeta.name)?;
        }
        Ok(())
    }

    pub fn lower_record_arg(
        &mut self,
        expr: &Expr,
        rec_name: &str,
        mode: ParamMode,
    ) -> Result<Value, AotError> {
        if let Some((actual, ptr, off)) = self.resolve_record_lvalue(expr)? {
            if actual != rec_name {
                return self.fail(format!("expected record `{rec_name}`, got `{actual}`"));
            }
            return Ok(self.offset_ptr(ptr, off));
        }
        if mode == ParamMode::Edit {
            return self.fail(format!("`edit` record `{rec_name}` argument must be a mutable place"));
        }
        let Some(meta) = self.ctx.records.get(rec_name) else {
            return self.fail(format!("unknown record `{rec_name}`"));
        };
        let (_, ptr) = self.alloc_stack_agg(meta.byte_size);
        self.emit_record_into(expr, rec_name, ptr)?;
        Ok(ptr)
    }

    pub fn lower_choice_arg(
        &mut self,
        expr: &Expr,
        choice_name: &str,
        mode: ParamMode,
    ) -> Result<Value, AotError> {
        if let Some((actual, ptr, off)) = self.resolve_choice_lvalue(expr)? {
            if actual != choice_name {
                return self.fail(format!("expected choice `{choice_name}`, got `{actual}`"));
            }
            return Ok(self.offset_ptr(ptr, off));
        }
        if mode == ParamMode::Edit {
            return self.fail(format!("`edit` choice `{choice_name}` argument must be a mutable place"));
        }
        let Some(layout) = self.ctx.choices.get(choice_name) else {
            return self.fail(format!("unknown choice `{choice_name}`"));
        };
        let (_, ptr) = self.alloc_stack_agg(layout.size_bytes);
        self.emit_choice_into(expr, choice_name, ptr)?;
        Ok(ptr)
    }

        pub fn emit_record_into(
        &mut self,
        expr: &Expr,
        expected: &str,
        dst: Value,
    ) -> Result<(), AotError> {
        match expr {
            Expr::Call { callee, args, .. } if callee == expected => {
                self.write_record_init(callee, args, dst)
            }
            Expr::Call { callee, args, .. } => {
                if let Some(meta) = self.ctx.funcs.get(callee)
                    && meta.ret_kind == AotTypeKind::Record(expected.to_string())
                {
                    let _ = self.emit_call(callee, args, Some(dst))?;
                    return Ok(());
                }
                self.fail(format!("expression does not produce record `{expected}`"))
            }
            Expr::Var(vname, _) => {
                let Some(binding) = self.bindings.get(vname).cloned() else {
                    return self.fail(format!("unknown record `{vname}`"));
                };
                let Some((rec_name, src)) = self.resolve_record_base(&binding) else {
                    return self.fail(format!("expected record `{expected}`, got `{vname}`"));
                };
                if rec_name != expected {
                    return self.fail(format!("expected `{expected}`, got `{rec_name}`"));
                }
                let size = self.ctx.records.get(&rec_name).map_or(8, |m| m.byte_size);
                copy_slot_bytes(self.builder, src, dst, size);
                Ok(())
            }
            Expr::FieldAccess { base, field, .. } => {
                let Some((parent, ptr, base_off)) = self.resolve_record_addr(base)? else {
                    return self.fail(format!("cannot resolve record base for `.{field}`"));
                };
                let Some(fmeta) = self.ctx.records.get(&parent).and_then(|m| m.field(field)) else {
                    return self.fail(format!("unknown field `{field}` on `{parent}`"));
                };
                if fmeta.kind != AotTypeKind::Record(expected.to_string()) {
                    return self.fail(format!("field `{parent}.{field}` is not `{expected}`"));
                }
                let Some(total) = base_off.checked_add(fmeta.offset) else {
                    return self.fail("record field offset overflow");
                };
                let src = self.offset_ptr(ptr, total);
                let size = self.ctx.records.get(expected).map_or(8, |m| m.byte_size);
                copy_slot_bytes(self.builder, src, dst, size);
                Ok(())
            }
            Expr::UnitWrap { expr, .. } => self.emit_record_into(expr, expected, dst),
            _ => self.fail(format!("unsupported `{expected}` record expression in AOT")),
        }
    }

    pub fn emit_choice_into(
        &mut self,
        expr: &Expr,
        expected: &str,
        dst: Value,
    ) -> Result<(), AotError> {
        match expr {
            Expr::Var(vname, _) => {
                if let Some(binding) = self.bindings.get(vname).cloned()
                    && let Some((cname, src)) = self.resolve_choice_base(&binding)
                {
                    if cname != expected {
                        return self.fail(format!("expected `{expected}`, got `{cname}`"));
                    }
                    let size = self.ctx.choices.get(&cname).map_or(8, |l| l.size_bytes);
                    copy_slot_bytes(self.builder, src, dst, size);
                    return Ok(());
                }
                if let Some((cname, var_idx)) = self.ctx.variants.get(vname).cloned() {
                    if cname != expected {
                        return self.fail(format!("variant `{vname}` is `{cname}`, not `{expected}`"));
                    }
                    return self.write_variant_init(&cname, var_idx, &[], dst);
                }
                self.fail(format!("expected choice `{expected}`, got `{vname}`"))
            }
            Expr::Call { callee, args, .. } => {
                if let Some((cname, var_idx)) = self.ctx.variants.get(callee).cloned() {
                    if cname != expected {
                        return self.fail(format!("variant `{callee}` is `{cname}`, not `{expected}`"));
                    }
                    return self.write_variant_init(&cname, var_idx, args, dst);
                }
                if let Some(meta) = self.ctx.funcs.get(callee)
                    && meta.ret_kind == AotTypeKind::Choice(expected.to_string())
                {
                    let _ = self.emit_call(callee, args, Some(dst))?;
                    return Ok(());
                }
                self.fail(format!("expression does not produce choice `{expected}`"))
            }
            Expr::FieldAccess { base, field, .. } => {
                let Some((parent, ptr, base_off)) = self.resolve_record_addr(base)? else {
                    return self.fail(format!("cannot resolve record base for `.{field}`"));
                };
                let Some(fmeta) = self.ctx.records.get(&parent).and_then(|m| m.field(field)) else {
                    return self.fail(format!("unknown field `{field}` on `{parent}`"));
                };
                if fmeta.kind != AotTypeKind::Choice(expected.to_string()) {
                    return self.fail(format!("field `{parent}.{field}` is not `{expected}`"));
                }
                let Some(total) = base_off.checked_add(fmeta.offset) else {
                    return self.fail("choice field offset overflow");
                };
                let src = self.offset_ptr(ptr, total);
                let size = self.ctx.choices.get(expected).map_or(8, |l| l.size_bytes);
                copy_slot_bytes(self.builder, src, dst, size);
                Ok(())
            }
            Expr::UnitWrap { expr, .. } => self.emit_choice_into(expr, expected, dst),
            _ => self.fail(format!("unsupported `{expected}` choice expression in AOT")),
        }
    }

    pub fn emit_agg_into_safe(
        &mut self,
        expr: &Expr,
        kind: &AotTypeKind,
        dst: Value,
    ) -> Result<(), AotError> {
        match kind {
            AotTypeKind::Record(rec_name) => {
                let size = self.ctx.records.get(rec_name).map_or(8, |m| m.byte_size);
                let (_, tmp) = self.alloc_stack_agg(size);
                self.emit_record_into(expr, rec_name, tmp)?;
                copy_slot_bytes(self.builder, tmp, dst, size);
                Ok(())
            }
            AotTypeKind::Choice(cname) => {
                let size = self.ctx.choices.get(cname).map_or(8, |l| l.size_bytes);
                let (_, tmp) = self.alloc_stack_agg(size);
                self.emit_choice_into(expr, cname, tmp)?;
                copy_slot_bytes(self.builder, tmp, dst, size);
                Ok(())
            }
            AotTypeKind::Scalar(_) => self.fail("invalid aggregate destination kind"),
        }
    }
}
