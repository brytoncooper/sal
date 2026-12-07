//! AOT function body, statement, binding, and frame-lifecycle lowering into Cranelift IR.

use super::AotError;
use super::dec_scope::{AotDecMode, aot_kind_has_decimal, compute_dec_mode};
use super::decimal::AotRuntimeImports;
use super::layout::{AotChoiceMeta, AotRecordMeta, AotTypeKind, classify_aot_type};
use crate::jit::{ClifScalar, clif_type_of, lower_zero_scalar, scalar_of_type_expr};
use cranelift_codegen::ir::{
    Block, Function, InstBuilder, MemFlagsData, StackSlot, StackSlotData, StackSlotKind, Type,
    Value, types,
};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::FuncId;
use cranelift_object::ObjectModule;
use sal_core::ast::{Expr, FnDecl, FnSig, ParamMode, Stmt, TypeExpr};
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub struct AotFnMeta<'a> {
    pub sig: &'a FnSig,
    pub id: FuncId,
    pub ret_kind: AotTypeKind,
    pub ret_scalar: ClifScalar,
}

pub struct AotContext<'a> {
    pub units: &'a BTreeMap<String, TypeExpr>,
    pub records: &'a BTreeMap<String, AotRecordMeta>,
    pub choices: &'a BTreeMap<String, AotChoiceMeta>,
    pub variants: &'a BTreeMap<String, (String, usize)>,
    pub funcs: &'a BTreeMap<String, AotFnMeta<'a>>,
    pub ptr_ty: Type,
    pub module_uses_decimal: bool,
}

#[derive(Debug, Clone)]
pub(super) enum AotBinding {
    Scalar { var: Variable, scalar: ClifScalar },
    EditScalar { ptr_var: Variable, scalar: ClifScalar },
    RecordStack { record: String, slot: StackSlot },
    RecordPtr { record: String, ptr_var: Variable },
    ChoiceStack { choice: String, slot: StackSlot },
    ChoicePtr { choice: String, ptr_var: Variable },
}

pub(super) struct ObjectFnLowerer<'a, 'b, 'c> {
    pub(super) fn_name: &'a str,
    pub(super) ret_kind: AotTypeKind,
    pub(super) ret_scalar: ClifScalar,
    pub(super) builder: &'b mut FunctionBuilder<'c>,
    pub(super) obj_mod: &'b mut ObjectModule,
    pub(super) ctx: &'a AotContext<'a>,
    pub(super) rt_imports: &'b mut AotRuntimeImports,
    pub(super) bindings: BTreeMap<String, AotBinding>,
    pub(super) sret_val: Option<Value>,
    pub(super) dec_mode: AotDecMode,
    pub(super) dec_mark: Option<Value>,
    pub(super) edit_dec_params: Vec<(Variable, AotTypeKind)>,
    pub(super) block_closed: bool,
}

impl<'a, 'b, 'c> ObjectFnLowerer<'a, 'b, 'c> {
    pub fn fail<T>(&self, detail: impl Into<String>) -> Result<T, AotError> {
        Err(AotError::Lower {
            function: self.fn_name.to_string(),
            message: detail.into(),
        })
    }

    pub fn alloc_stack_agg(&mut self, byte_size: u32) -> (StackSlot, Value) {
        let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            byte_size,
            3,
        ));
        let ptr = self.builder.ins().stack_addr(self.ctx.ptr_ty, slot, 0);
        (slot, ptr)
    }

    fn emit_let(
        &mut self,
        name: &str,
        declared_ty: Option<&TypeExpr>,
        value: &Expr,
    ) -> Result<(), AotError> {
        match self.expr_agg_kind(value) {
            Some(AotTypeKind::Record(rec_name)) => {
                let size = self.ctx.records.get(&rec_name).map_or(8, |m| m.byte_size);
                let (slot, base) = self.alloc_stack_agg(size);
                self.emit_record_into(value, &rec_name, base)?;
                self.bindings
                    .insert(name.to_string(), AotBinding::RecordStack { record: rec_name, slot });
                Ok(())
            }
            Some(AotTypeKind::Choice(choice_name)) => {
                let size = self.ctx.choices.get(&choice_name).map_or(8, |l| l.size_bytes);
                let (slot, base) = self.alloc_stack_agg(size);
                self.emit_choice_into(value, &choice_name, base)?;
                self.bindings
                    .insert(name.to_string(), AotBinding::ChoiceStack { choice: choice_name, slot });
                Ok(())
            }
            _ => {
                let hint = declared_ty.map(|t| scalar_of_type_expr(t, self.ctx.units));
                let (val, scalar) = self.emit_scalar_hint(value, hint)?;
                let final_scalar = hint.unwrap_or(scalar);
                let expected = clif_type_of(final_scalar);
                let actual = self.builder.func.dfg.value_type(val);
                if actual != expected {
                    return self.fail(format!("let `{name}` expects {expected}, got {actual}"));
                }
                let var = self.builder.declare_var(expected);
                self.builder.def_var(var, val);
                self.bindings
                    .insert(name.to_string(), AotBinding::Scalar { var, scalar: final_scalar });
                Ok(())
            }
        }
    }

        fn emit_assign(&mut self, target: &Expr, value: &Expr) -> Result<(), AotError> {
        match target {
            Expr::Var(vname, _) => match self.bindings.get(vname).cloned() {
                Some(AotBinding::Scalar { var, scalar }) => {
                    let rhs = self.emit_checked_scalar(value, scalar, vname)?;
                    self.builder.def_var(var, rhs);
                    Ok(())
                }
                Some(AotBinding::EditScalar { ptr_var, scalar }) => {
                    let rhs = self.emit_checked_scalar(value, scalar, vname)?;
                    let ptr = self.builder.use_var(ptr_var);
                    self.builder.ins().store(MemFlagsData::trusted(), rhs, ptr, 0);
                    Ok(())
                }
                Some(binding @ (AotBinding::RecordStack { .. } | AotBinding::RecordPtr { .. })) => {
                    let Some((rec_name, dst)) = self.resolve_record_base(&binding) else {
                        return self.fail(format!("cannot resolve record `{vname}`"));
                    };
                    self.emit_agg_into_safe(value, &AotTypeKind::Record(rec_name), dst)
                }
                Some(binding @ (AotBinding::ChoiceStack { .. } | AotBinding::ChoicePtr { .. })) => {
                    let Some((choice_name, dst)) = self.resolve_choice_base(&binding) else {
                        return self.fail(format!("cannot resolve choice `{vname}`"));
                    };
                    self.emit_agg_into_safe(value, &AotTypeKind::Choice(choice_name), dst)
                }
                None => self.fail(format!("cannot assign to unknown `{vname}`")),
            },
            Expr::FieldAccess { base, field, .. } => match self.resolve_field_lvalue(base, field)? {
                Some((ptr, off, AotTypeKind::Scalar(fscalar))) => {
                    let rhs = self.emit_checked_scalar(value, fscalar, field)?;
                    self.builder.ins().store(MemFlagsData::trusted(), rhs, ptr, off);
                    Ok(())
                }
                Some((ptr, off, kind @ (AotTypeKind::Record(_) | AotTypeKind::Choice(_)))) => {
                    let dst = self.offset_ptr(ptr, off);
                    self.emit_agg_into_safe(value, &kind, dst)
                }
                None => self.fail("unsupported nested field assignment in AOT"),
            },
            _ => self.fail("unsupported assignment target in AOT"),
        }
    }

    fn emit_return(&mut self, value: Option<&Expr>) -> Result<(), AotError> {
        let ret_val = if let Some(sret) = self.sret_val {
            let Some(expr) = value else {
                return self.fail("aggregate function must return a value");
            };
            let kind = self.ret_kind.clone();
            self.emit_agg_into_safe(expr, &kind, sret)?;
            self.builder.ins().iconst(types::I64, 0)
        } else {
            match value {
                Some(expr) => {
                    let (val, _) = self.emit_scalar_hint(expr, Some(self.ret_scalar))?;
                    let expected = clif_type_of(self.ret_scalar);
                    let actual = self.builder.func.dfg.value_type(val);
                    if actual != expected {
                        return self.fail(format!(
                            "return type mismatch: expected {expected}, got {actual}"
                        ));
                    }
                    val
                }
                None => lower_zero_scalar(self.builder, self.ret_scalar),
            }
        };
        self.emit_dec_frame_release(Some(ret_val))?;
        self.builder.ins().return_(&[ret_val]);
        self.block_closed = true;
        Ok(())
    }

    pub fn emit_block_branch(&mut self, target: Block, body: &[Stmt], join: Block) -> Result<bool, AotError> {
        self.builder.switch_to_block(target);
        self.builder.seal_block(target);
        self.block_closed = false;
        let saved = self.bindings.clone();
        let res = self.emit_stmts(body);
        self.bindings = saved;
        res?;
        if !self.block_closed {
            self.builder.ins().jump(join, &[]);
        }
        Ok(self.block_closed)
    }

    pub fn emit_stmts(&mut self, stmts: &[Stmt]) -> Result<(), AotError> {
        for stmt in stmts {
            if self.block_closed {
                break;
            }
            match stmt {
                Stmt::Let { name, ty, value, .. } => self.emit_let(name, ty.as_ref(), value)?,
                Stmt::Assign { target, value, .. } => self.emit_assign(target, value)?,
                Stmt::Return { value, .. } => self.emit_return(value.as_ref())?,
                Stmt::Expr { expr, .. } => match self.expr_agg_kind(expr) {
                    Some(AotTypeKind::Record(rec_name)) => {
                        let size = self.ctx.records.get(&rec_name).map_or(8, |m| m.byte_size);
                        let (_, tmp) = self.alloc_stack_agg(size);
                        self.emit_record_into(expr, &rec_name, tmp)?;
                    }
                    Some(AotTypeKind::Choice(cname)) => {
                        let size = self.ctx.choices.get(&cname).map_or(8, |l| l.size_bytes);
                        let (_, tmp) = self.alloc_stack_agg(size);
                        self.emit_choice_into(expr, &cname, tmp)?;
                    }
                    _ => {
                        let _ = self.emit_scalar(expr)?;
                    }
                },
                Stmt::If { cond, then_body, else_body, .. } => {
                    let (cond_val, _) = self.emit_scalar(cond)?;
                    let then_blk = self.builder.create_block();
                    let else_blk = self.builder.create_block();
                    let join_blk = self.builder.create_block();
                    self.builder.ins().brif(cond_val, then_blk, &[], else_blk, &[]);
                    let then_done = self.emit_block_branch(then_blk, then_body, join_blk)?;
                    let else_done = self.emit_block_branch(else_blk, else_body, join_blk)?;
                    if then_done && else_done {
                        self.builder.seal_block(join_blk);
                        self.block_closed = true;
                    } else {
                        self.builder.switch_to_block(join_blk);
                        self.builder.seal_block(join_blk);
                        self.block_closed = false;
                    }
                }
                Stmt::While { cond, body, .. } => {
                    let head_blk = self.builder.create_block();
                    let body_blk = self.builder.create_block();
                    let exit_blk = self.builder.create_block();
                    self.builder.ins().jump(head_blk, &[]);
                    self.builder.switch_to_block(head_blk);
                    let (cond_val, _) = self.emit_scalar(cond)?;
                    self.builder.ins().brif(cond_val, body_blk, &[], exit_blk, &[]);
                    let _ = self.emit_block_branch(body_blk, body, head_blk)?;
                    self.builder.seal_block(head_blk);
                    self.builder.switch_to_block(exit_blk);
                    self.builder.seal_block(exit_blk);
                    self.block_closed = false;
                }
                Stmt::Match { scrutinee, arms, .. } => self.emit_match(scrutinee, arms)?,
            }
        }
        Ok(())
    }

        fn bind_params(&mut self, decl: &FnDecl, entry_vals: &[Value]) {
        for (idx, param) in decl.sig.params.iter().enumerate() {
            let val = entry_vals[idx];
            let kind = classify_aot_type(&param.ty, self.ctx.units, self.ctx.records, self.ctx.choices);
            let is_edit_dec = param.mode == ParamMode::Edit && aot_kind_has_decimal(&kind, self.ctx);
            match kind {
                AotTypeKind::Record(rec_name) => {
                    let ptr_var = self.builder.declare_var(self.ctx.ptr_ty);
                    self.builder.def_var(ptr_var, val);
                    if is_edit_dec {
                        self.edit_dec_params.push((ptr_var, AotTypeKind::Record(rec_name.clone())));
                    }
                    self.bindings.insert(
                        param.name.clone(),
                        AotBinding::RecordPtr { record: rec_name, ptr_var },
                    );
                }
                AotTypeKind::Choice(cname) => {
                    let ptr_var = self.builder.declare_var(self.ctx.ptr_ty);
                    self.builder.def_var(ptr_var, val);
                    if is_edit_dec {
                        self.edit_dec_params.push((ptr_var, AotTypeKind::Choice(cname.clone())));
                    }
                    self.bindings.insert(
                        param.name.clone(),
                        AotBinding::ChoicePtr { choice: cname, ptr_var },
                    );
                }
                AotTypeKind::Scalar(scalar) if param.mode == ParamMode::Edit => {
                    let ptr_var = self.builder.declare_var(self.ctx.ptr_ty);
                    self.builder.def_var(ptr_var, val);
                    if is_edit_dec {
                        self.edit_dec_params.push((ptr_var, AotTypeKind::Scalar(scalar)));
                    }
                    self.bindings.insert(
                        param.name.clone(),
                        AotBinding::EditScalar { ptr_var, scalar },
                    );
                }
                AotTypeKind::Scalar(scalar) => {
                    let var = self.builder.declare_var(clif_type_of(scalar));
                    self.builder.def_var(var, val);
                    self.bindings
                        .insert(param.name.clone(), AotBinding::Scalar { var, scalar });
                }
            }
        }
    }

    pub fn emit_fn_body(&mut self, decl: &FnDecl, entry_vals: &[Value]) -> Result<(), AotError> {
        self.bind_params(decl, entry_vals);
        self.dec_mark = self.emit_dec_frame_mark()?;
        self.emit_stmts(&decl.body)?;
        if !self.block_closed {
            let zero = lower_zero_scalar(self.builder, self.ret_scalar);
            self.emit_dec_frame_release(None)?;
            self.builder.ins().return_(&[zero]);
        }
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
pub fn lower_object_fn(
    func: &mut Function,
    fn_ctx: &mut FunctionBuilderContext,
    obj_mod: &mut ObjectModule,
    ctx: &AotContext<'_>,
    rt_imports: &mut AotRuntimeImports,
    decl: &FnDecl,
    meta: &AotFnMeta<'_>,
    frontend_config: TargetFrontendConfig,
) -> Result<(), AotError> {
    let mut builder = FunctionBuilder::new(func, fn_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let entry_vals: Vec<Value> = builder.block_params(entry).to_vec();
    let has_sret = matches!(meta.ret_kind, AotTypeKind::Record(_) | AotTypeKind::Choice(_));
    let sret_val = has_sret.then(|| entry_vals[decl.sig.params.len()]);
    let dec_mode = compute_dec_mode(&decl.sig, &meta.ret_kind, ctx);
    let mut lowerer = ObjectFnLowerer {
        fn_name: &decl.sig.name,
        ret_kind: meta.ret_kind.clone(),
        ret_scalar: meta.ret_scalar,
        builder: &mut builder,
        obj_mod,
        ctx,
        rt_imports,
        bindings: BTreeMap::new(),
        sret_val,
        dec_mode,
        dec_mark: None,
        edit_dec_params: Vec::new(),
        block_closed: false,
    };
    lowerer.emit_fn_body(decl, &entry_vals)?;
    builder.finalize(frontend_config);
    Ok(())
}
