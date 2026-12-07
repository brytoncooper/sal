//! AOT nested record/choice place (lvalue), scalar `edit` call-arg, and rvalue address helpers.

use super::AotError;
use super::layout::{AotTypeKind, classify_aot_type};
use super::lower::{AotBinding, ObjectFnLowerer};
use crate::jit::{ClifScalar, clif_type_of};
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value};
use cranelift_frontend::Variable;
use sal_core::ast::{CallArg, Expr, Param, ParamMode};

#[derive(Debug, Clone, Copy)]
pub(super) struct ScalarWriteback {
    var: Variable,
    ptr: Value,
    scalar: ClifScalar,
}

impl<'a, 'b, 'c> ObjectFnLowerer<'a, 'b, 'c> {
    pub fn emit_checked_scalar(
        &mut self,
        value: &Expr,
        scalar: ClifScalar,
        label: &str,
    ) -> Result<Value, AotError> {
        let (rhs, _) = self.emit_scalar_hint(value, Some(scalar))?;
        let actual = self.builder.func.dfg.value_type(rhs);
        if actual != clif_type_of(scalar) {
            return self.fail(format!("cannot assign {actual} to `{label}` ({scalar:?})"));
        }
        Ok(rhs)
    }

    pub fn offset_ptr(&mut self, base: Value, offset: i32) -> Value {
        if offset == 0 {
            base
        } else {
            self.builder.ins().iadd_imm_s(base, i64::from(offset))
        }
    }

    pub fn resolve_record_base(&mut self, binding: &AotBinding) -> Option<(String, Value)> {
        match binding {
            AotBinding::RecordStack { record, slot } => {
                let addr = self.builder.ins().stack_addr(self.ctx.ptr_ty, *slot, 0);
                Some((record.clone(), addr))
            }
            AotBinding::RecordPtr { record, ptr_var } => {
                Some((record.clone(), self.builder.use_var(*ptr_var)))
            }
            _ => None,
        }
    }

    pub fn resolve_choice_base(&mut self, binding: &AotBinding) -> Option<(String, Value)> {
        match binding {
            AotBinding::ChoiceStack { choice, slot } => {
                let addr = self.builder.ins().stack_addr(self.ctx.ptr_ty, *slot, 0);
                Some((choice.clone(), addr))
            }
            AotBinding::ChoicePtr { choice, ptr_var } => {
                Some((choice.clone(), self.builder.use_var(*ptr_var)))
            }
            _ => None,
        }
    }

    pub fn resolve_record_lvalue(
        &mut self,
        expr: &Expr,
    ) -> Result<Option<(String, Value, i32)>, AotError> {
        match expr {
            Expr::Var(vname, _) => {
                let Some(binding) = self.bindings.get(vname).cloned() else {
                    return Ok(None);
                };
                Ok(self.resolve_record_base(&binding).map(|(r, p)| (r, p, 0)))
            }
            Expr::FieldAccess { base, field, .. } => {
                let Some((parent, ptr, base_off)) = self.resolve_record_lvalue(base)? else {
                    return Ok(None);
                };
                let Some(fmeta) = self.ctx.records.get(&parent).and_then(|m| m.field(field)) else {
                    return Ok(None);
                };
                let AotTypeKind::Record(inner) = &fmeta.kind else {
                    return Ok(None);
                };
                let Some(total) = base_off.checked_add(fmeta.offset) else {
                    return self.fail("nested record offset overflow");
                };
                Ok(Some((inner.clone(), ptr, total)))
            }
            _ => Ok(None),
        }
    }

    pub fn resolve_choice_lvalue(
        &mut self,
        expr: &Expr,
    ) -> Result<Option<(String, Value, i32)>, AotError> {
        match expr {
            Expr::Var(vname, _) => {
                let Some(binding) = self.bindings.get(vname).cloned() else {
                    return Ok(None);
                };
                Ok(self.resolve_choice_base(&binding).map(|(c, p)| (c, p, 0)))
            }
            Expr::FieldAccess { base, field, .. } => {
                let Some((parent, ptr, base_off)) = self.resolve_record_lvalue(base)? else {
                    return Ok(None);
                };
                let Some(fmeta) = self.ctx.records.get(&parent).and_then(|m| m.field(field)) else {
                    return Ok(None);
                };
                let AotTypeKind::Choice(inner) = &fmeta.kind else {
                    return Ok(None);
                };
                let Some(total) = base_off.checked_add(fmeta.offset) else {
                    return self.fail("nested choice offset overflow");
                };
                Ok(Some((inner.clone(), ptr, total)))
            }
            _ => Ok(None),
        }
    }

    pub fn resolve_field_lvalue(
        &mut self,
        base: &Expr,
        field: &str,
    ) -> Result<Option<(Value, i32, AotTypeKind)>, AotError> {
        let Some((rec_name, ptr, base_off)) = self.resolve_record_lvalue(base)? else {
            return Ok(None);
        };
        let Some(fmeta) = self.ctx.records.get(&rec_name).and_then(|m| m.field(field)) else {
            return Ok(None);
        };
        let Some(total) = base_off.checked_add(fmeta.offset) else {
            return self.fail("field offset overflow");
        };
        Ok(Some((ptr, total, fmeta.kind.clone())))
    }

    pub fn resolve_record_addr(
        &mut self,
        expr: &Expr,
    ) -> Result<Option<(String, Value, i32)>, AotError> {
        if let Some(lv) = self.resolve_record_lvalue(expr)? {
            return Ok(Some(lv));
        }
        let Some(AotTypeKind::Record(rec_name)) = self.expr_agg_kind(expr) else {
            return Ok(None);
        };
        let size = self.ctx.records.get(&rec_name).map_or(8, |m| m.byte_size);
        let (_, tmp) = self.alloc_stack_agg(size);
        self.emit_record_into(expr, &rec_name, tmp)?;
        Ok(Some((rec_name, tmp, 0)))
    }

    pub fn lower_edit_scalar_arg(
        &mut self,
        expr: &Expr,
        expected: ClifScalar,
        writebacks: &mut Vec<ScalarWriteback>,
    ) -> Result<Value, AotError> {
        match expr {
            Expr::Var(vname, _) => match self.bindings.get(vname).cloned() {
                Some(AotBinding::EditScalar { ptr_var, scalar }) => {
                    if scalar != expected {
                        return self.fail(format!(
                            "`edit` scalar `{vname}` expects {expected:?}, got {scalar:?}"
                        ));
                    }
                    Ok(self.builder.use_var(ptr_var))
                }
                Some(AotBinding::Scalar { var, scalar }) => {
                    if scalar != expected {
                        return self.fail(format!(
                            "`edit` scalar `{vname}` expects {expected:?}, got {scalar:?}"
                        ));
                    }
                    let (_, ptr) = self.alloc_stack_agg(8);
                    let cur = self.builder.use_var(var);
                    self.builder.ins().store(MemFlagsData::trusted(), cur, ptr, 0);
                    writebacks.push(ScalarWriteback { var, ptr, scalar });
                    Ok(ptr)
                }
                _ => self.fail(format!("`edit` scalar `{vname}` must be a mutable scalar place")),
            },
            Expr::FieldAccess { base, field, .. } => match self.resolve_field_lvalue(base, field)? {
                Some((ptr, off, AotTypeKind::Scalar(fscalar))) => {
                    if fscalar != expected {
                        return self.fail(format!(
                            "`edit` field `.{field}` expects {expected:?}, got {fscalar:?}"
                        ));
                    }
                    Ok(self.offset_ptr(ptr, off))
                }
                _ => self.fail(format!("cannot pass field `.{field}` as `edit` scalar")),
            },
            _ => self.fail("`edit` scalar argument must be a mutable place"),
        }
    }

    pub fn lower_call_args(
        &mut self,
        args: &[CallArg],
        params: &[Param],
        sret: Option<Value>,
    ) -> Result<(Vec<Value>, Vec<ScalarWriteback>), AotError> {
        let mut lowered = Vec::with_capacity(args.len() + usize::from(sret.is_some()));
        let mut writebacks = Vec::new();
        for (arg, param) in args.iter().zip(params.iter()) {
            match classify_aot_type(&param.ty, self.ctx.units, self.ctx.records, self.ctx.choices) {
                AotTypeKind::Record(rec_name) => {
                    lowered.push(self.lower_record_arg(&arg.expr, &rec_name, param.mode)?);
                }
                AotTypeKind::Choice(cname) => {
                    lowered.push(self.lower_choice_arg(&arg.expr, &cname, param.mode)?);
                }
                AotTypeKind::Scalar(pscalar) if param.mode == ParamMode::Edit => {
                    let ptr = self.lower_edit_scalar_arg(&arg.expr, pscalar, &mut writebacks)?;
                    lowered.push(ptr);
                }
                AotTypeKind::Scalar(pscalar) => {
                    let (val, _) = self.emit_scalar_hint(&arg.expr, Some(pscalar))?;
                    lowered.push(val);
                }
            }
        }
        if let Some(out_ptr) = sret {
            lowered.push(out_ptr);
        }
        Ok((lowered, writebacks))
    }

    pub fn emit_edit_scalar_writebacks(&mut self, writebacks: &[ScalarWriteback]) {
        for &wb in writebacks {
            let updated =
                self.builder
                    .ins()
                    .load(clif_type_of(wb.scalar), MemFlagsData::trusted(), wb.ptr, 0);
            self.builder.def_var(wb.var, updated);
        }
    }

    pub fn expr_agg_kind(&self, expr: &Expr) -> Option<AotTypeKind> {
        match expr {
            Expr::Var(vname, _) => match self.bindings.get(vname) {
                Some(
                    AotBinding::RecordStack { record, .. } | AotBinding::RecordPtr { record, .. },
                ) => Some(AotTypeKind::Record(record.clone())),
                Some(
                    AotBinding::ChoiceStack { choice, .. } | AotBinding::ChoicePtr { choice, .. },
                ) => Some(AotTypeKind::Choice(choice.clone())),
                Some(AotBinding::Scalar { .. } | AotBinding::EditScalar { .. }) => None,
                None => self
                    .ctx
                    .variants
                    .get(vname)
                    .map(|(cname, _)| AotTypeKind::Choice(cname.clone())),
            },
            Expr::Call { callee, .. } => {
                if self.ctx.records.contains_key(callee) {
                    return Some(AotTypeKind::Record(callee.clone()));
                }
                if let Some((cname, _)) = self.ctx.variants.get(callee) {
                    return Some(AotTypeKind::Choice(cname.clone()));
                }
                self.ctx.funcs.get(callee).and_then(|meta| {
                    matches!(meta.ret_kind, AotTypeKind::Record(_) | AotTypeKind::Choice(_))
                        .then(|| meta.ret_kind.clone())
                })
            }
            Expr::FieldAccess { base, field, .. } => {
                let AotTypeKind::Record(rec_name) = self.expr_agg_kind(base)? else {
                    return None;
                };
                let fmeta = self.ctx.records.get(&rec_name)?.field(field)?;
                matches!(fmeta.kind, AotTypeKind::Record(_) | AotTypeKind::Choice(_))
                    .then(|| fmeta.kind.clone())
            }
            Expr::UnitWrap { expr, .. } => self.expr_agg_kind(expr),
            _ => None,
        }
    }
}
