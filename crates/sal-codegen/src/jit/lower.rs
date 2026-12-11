use super::arrays::agg_local;
use super::builtins::BuiltinCache;
use super::checked::{ClifTargetMode, TrapSink};
use super::choice::{ChoiceLayout, copy_slot_bytes, offset_ptr};
use super::control::BranchSink;
use super::dec_scope::{DecFrameMode, dec_frame_mode, emit_dec_mark, emit_dec_release, type_may_contain_decimal};
use super::numeric::lower_zero_scalar;
use super::{ClifScalar, JitError, JitType, clif_type_of, jit_type_of, scalar_of_type_expr};
use cranelift_codegen::ir::{Block, Function, InstBuilder, MemFlagsData, StackSlot, StackSlotData, StackSlotKind, Type, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::{FuncId, Module as ClifModule};
use sal_core::ast::{ChoiceDecl, Expr, FnDecl, FnSig, ParamMode, RecordDecl, Stmt, TypeExpr};
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub struct RecordFieldLayout { pub offset: i32, pub kind: JitType }

#[derive(Debug, Clone)]
pub struct RecordLayout { pub field_offsets: BTreeMap<String, RecordFieldLayout>, pub size_bytes: u32 }

#[derive(Debug, Clone)]
pub enum SlotAddr { Stack(StackSlot), Ptr(Variable) }

#[derive(Debug, Clone)]
pub enum LocalSlot {
    Scalar { var: Variable, ty: ClifScalar },
    EditScalar { ptr_var: Variable, ty: ClifScalar },
    Record { rec_name: String, addr: SlotAddr },
    Choice { choice_name: String, addr: SlotAddr },
    /// A fixed-size array; `ty` is always a [`JitType::Array`].
    Array { ty: JitType, addr: SlotAddr },
}

pub struct LowerEnv<'a> {
    pub units: &'a BTreeMap<String, TypeExpr>,
    pub records: &'a BTreeMap<String, RecordLayout>,
    pub record_decls: &'a BTreeMap<String, RecordDecl>,
    pub choice_decls: &'a BTreeMap<String, ChoiceDecl>,
    pub choices: &'a BTreeMap<String, ChoiceLayout>,
    pub variants: &'a BTreeMap<String, (String, usize)>,
    pub func_ids: &'a BTreeMap<String, FuncId>,
    pub fn_sigs: &'a BTreeMap<String, &'a FnSig>,
    pub ptr_ty: Type,
    pub frontend_config: TargetFrontendConfig,
    pub module_uses_decimal: bool,
    pub mode: ClifTargetMode,
    /// The module mentions `Own<T>`: enables the ownership (clone / drop) discipline.
    pub uses_own: bool,
}

pub struct FnLowerer<'a, 'b, 'c, M: ClifModule> {
    pub fn_name: &'a str,
    pub builder: &'b mut FunctionBuilder<'c>,
    pub jit_module: &'b mut M,
    pub env: &'a LowerEnv<'a>,
    pub builtins: &'b mut BuiltinCache,
    pub locals: BTreeMap<String, LocalSlot>,
    pub ret_ty: JitType,
    pub sret_ptr: Option<Value>,
    pub dec_mode: DecFrameMode,
    pub dec_mark: Option<Value>,
    pub edit_dec_params: Vec<(Variable, JitType)>,
    pub contracts: &'a [sal_core::ast::ContractClause],
    pub param_locals: BTreeMap<String, LocalSlot>,
    pub old_slots: BTreeMap<usize, LocalSlot>,
    pub in_old_capture: bool,
    pub terminated: bool,
    /// Innermost-last `(break target, continue target)` blocks of the enclosing loops.
    pub loop_stack: Vec<(Block, Block)>,
    /// Source types of the locals in scope (for `Own`, typed containers and views).
    pub local_types: BTreeMap<String, TypeExpr>,
    /// Innermost-last managed values owned by each open lexical scope.
    pub(crate) own_scopes: Vec<Vec<super::own_scope::Owned>>,
    /// `own_scopes` depth at the entry of each enclosing loop (for `break` / `continue`).
    pub own_loop_depths: Vec<usize>,
}

impl<'a, 'b, 'c, M: ClifModule> FnLowerer<'a, 'b, 'c, M> {
    pub fn err<T>(&self, msg: impl Into<String>) -> Result<T, JitError> {
        Err(JitError::Lower { function: self.fn_name.to_string(), message: msg.into() })
    }

    pub fn ret_clif_ty(&self) -> Type {
        match self.ret_ty {
            JitType::Scalar(s) => clif_type_of(s),
            JitType::Record(_) | JitType::Choice(_) | JitType::Array(..) => types::I64,
        }
    }

    pub fn bail_if_arith_error(&mut self) -> Result<(), JitError> {
        let (fn_name, ret_clif_ty) = (self.fn_name, self.ret_clif_ty());
        let mut trap = TrapSink { mode: self.env.mode, fn_name, ret_clif_ty, module: self.jit_module, builtins: self.builtins };
        trap.emit_bail_if_arith_error(self.builder)
            .map_err(|message| JitError::Lower { function: fn_name.to_string(), message })
    }

    pub fn record_addr_val(&mut self, addr: &SlotAddr) -> Value {
        match addr {
            SlotAddr::Stack(slot) => self.builder.ins().stack_addr(self.env.ptr_ty, *slot, 0),
            SlotAddr::Ptr(var) => self.builder.use_var(*var),
        }
    }

    pub fn alloc_record_slot(&mut self, size_bytes: u32) -> (StackSlot, Value) {
        let data = StackSlotData::new(StackSlotKind::ExplicitSlot, size_bytes, 3);
        let slot = self.builder.create_sized_stack_slot(data);
        (slot, self.builder.ins().stack_addr(self.env.ptr_ty, slot, 0))
    }

    pub fn expr_aggregate_kind(&self, expr: &Expr) -> Option<JitType> {
        if let Some(kind) = self.compound_aggregate_kind(expr) {
            return Some(kind);
        }
        match expr {
            Expr::Var(vname, _) => match self.locals.get(vname) {
                Some(LocalSlot::Record { rec_name, .. }) => Some(JitType::Record(rec_name.clone())),
                Some(LocalSlot::Choice { choice_name, .. }) => Some(JitType::Choice(choice_name.clone())),
                Some(LocalSlot::Array { ty, .. }) => Some(ty.clone()),
                Some(LocalSlot::Scalar { .. } | LocalSlot::EditScalar { .. }) => None,
                None => self.env.variants.get(vname).map(|(c, _)| JitType::Choice(c.clone())),
            },
            Expr::Call { callee, .. } => {
                if self.env.records.contains_key(callee) {
                    return Some(JitType::Record(callee.clone()));
                }
                if let Some((cname, _)) = self.env.variants.get(callee) {
                    return Some(JitType::Choice(cname.clone()));
                }
                self.env.fn_sigs.get(callee).and_then(|sig| {
                    let ret = jit_type_of(&sig.ret, self.env.units, self.env.records, self.env.choices);
                    (!matches!(ret, JitType::Scalar(_))).then_some(ret)
                })
            }
            Expr::FieldAccess { base, field, .. } => match self.expr_aggregate_kind(base)? {
                JitType::Record(rec_name) => {
                    let f = self.env.records.get(&rec_name)?.field_offsets.get(field)?;
                    (!matches!(f.kind, JitType::Scalar(_))).then(|| f.kind.clone())
                }
                _ => None,
            },
            Expr::UnitWrap { expr: inner, .. } => self.expr_aggregate_kind(inner),
            Expr::Old { expr: inner, .. } => {
                if let Some(slot) = self.old_slots.get(&super::contracts::old_expr_key(expr)) {
                    match slot {
                        LocalSlot::Record { rec_name, .. } => Some(JitType::Record(rec_name.clone())),
                        LocalSlot::Choice { choice_name, .. } => Some(JitType::Choice(choice_name.clone())),
                        LocalSlot::Array { ty, .. } => Some(ty.clone()),
                        LocalSlot::Scalar { .. } | LocalSlot::EditScalar { .. } => None,
                    }
                } else {
                    self.expr_aggregate_kind(inner)
                }
            }
            _ => None,
        }
    }

    // @sace-calls infer_type
    // @sace-calls lower_let_value
    // @sace-calls note_local_type
    // @sace-calls own_agg_sink
    // @sace-calls own_register_local
    // @sace-calls own_scalar_sink
    fn lower_let(&mut self, name: &str, declared_ty: Option<&TypeExpr>, value: &Expr) -> Result<(), JitError> {
        let src_ty = declared_ty.cloned().or_else(|| self.infer_type(value));
        self.lower_let_value(name, declared_ty, value, src_ty.as_ref())?;
        self.note_local_type(name, src_ty.clone());
        match src_ty {
            Some(ty) => self.own_register_local(name, &ty),
            None => Ok(()),
        }
    }

    fn lower_let_value(&mut self, name: &str, declared_ty: Option<&TypeExpr>, value: &Expr, src_ty: Option<&TypeExpr>) -> Result<(), JitError> {
        let declared = declared_ty
            .map(|t| jit_type_of(t, self.env.units, self.env.records, self.env.choices))
            .filter(|k| !matches!(k, JitType::Scalar(_)));
        match declared.or_else(|| self.expr_aggregate_kind(value)) {
            Some(kind) => {
                let (slot, dst) = self.alloc_record_slot(self.agg_size(&kind));
                self.lower_agg_into(value, &kind, dst)?;
                if let Some(ty) = src_ty {
                    self.own_agg_sink(value, ParamMode::Read, ty, dst)?;
                }
                self.locals.insert(name.to_string(), agg_local(kind, SlotAddr::Stack(slot)));
                Ok(())
            }
            None => {
                let hint = declared_ty.map(|t| scalar_of_type_expr(t, self.env.units));
                let (val, scalar) = self.lower_scalar_expr_hint(value, hint)?;
                let final_scalar = hint.unwrap_or(scalar);
                let expected_ty = clif_type_of(final_scalar);
                let actual_ty = self.builder.func.dfg.value_type(val);
                if actual_ty != expected_ty {
                    return self.err(format!("let `{name}` type mismatch: expected {expected_ty}, got {actual_ty}"));
                }
                let val = self.own_scalar_sink(value, ParamMode::Read, val)?;
                let var = self.builder.declare_var(expected_ty);
                self.builder.def_var(var, val);
                self.locals.insert(name.to_string(), LocalSlot::Scalar { var, ty: final_scalar });
                Ok(())
            }
        }
    }

    // @sace-calls expr_managed
    // @sace-calls own_replace
    // @sace-calls own_store_agg
    fn lower_assign(&mut self, target: &Expr, value: &Expr) -> Result<(), JitError> {
        let managed = self.expr_managed(target)?;
        if let Some(ty) = &managed
            && self.own_store_agg(target, value, ty)?
        {
            return Ok(());
        }
        let managed = managed.is_some();
        let eval_rhs = |this: &mut Self, ty: ClifScalar, label: &str| -> Result<Value, JitError> {
            let (rhs, _) = this.lower_scalar_expr_hint(value, Some(ty))?;
            let actual = this.builder.func.dfg.value_type(rhs);
            if actual != clif_type_of(ty) {
                return this.err(format!("cannot assign {actual} to {label} ({ty:?})"));
            }
            Ok(rhs)
        };
        match target {
            Expr::Var(vname, _) => match self.locals.get(vname).cloned() {
                Some(LocalSlot::Scalar { var, ty }) => {
                    let rhs = eval_rhs(self, ty, vname)?;
                    let old = self.builder.use_var(var);
                    let rhs = self.own_replace(managed, value, rhs, old)?;
                    self.builder.def_var(var, rhs);
                    Ok(())
                }
                Some(LocalSlot::EditScalar { ptr_var, ty }) => {
                    let rhs = eval_rhs(self, ty, vname)?;
                    let ptr = self.builder.use_var(ptr_var);
                    let old = self.builder.ins().load(clif_type_of(ty), MemFlagsData::trusted(), ptr, 0);
                    let rhs = self.own_replace(managed, value, rhs, old)?;
                    self.builder.ins().store(MemFlagsData::trusted(), rhs, ptr, 0);
                    Ok(())
                }
                Some(LocalSlot::Record { rec_name, addr }) => {
                    let dst = self.record_addr_val(&addr);
                    self.lower_agg_into_safe(value, &JitType::Record(rec_name), dst)
                }
                Some(LocalSlot::Choice { choice_name, addr }) => {
                    let dst = self.record_addr_val(&addr);
                    self.lower_agg_into_safe(value, &JitType::Choice(choice_name), dst)
                }
                Some(LocalSlot::Array { ty, addr }) => {
                    let dst = self.record_addr_val(&addr);
                    self.lower_agg_into_safe(value, &ty, dst)
                }
                None => self.err(format!("cannot assign to unknown `{vname}`")),
            },
            Expr::FieldAccess { base, field, .. } => match self.resolve_field_place(base, field, false)? {
                Some((ptr, off, JitType::Scalar(scalar))) => {
                    let rhs = eval_rhs(self, scalar, field)?;
                    let old = self.builder.ins().load(clif_type_of(scalar), MemFlagsData::trusted(), ptr, off);
                    let rhs = self.own_replace(managed, value, rhs, old)?;
                    self.builder.ins().store(MemFlagsData::trusted(), rhs, ptr, off);
                    Ok(())
                }
                Some((ptr, off, target_ty)) => {
                    let dst = offset_ptr(self.builder, ptr, off);
                    self.lower_agg_into_safe(value, &target_ty, dst)
                }
                None => self.err("unsupported field assignment target"),
            },
            _ => self.err("unsupported assignment target"),
        }
    }

    // @sace-calls own_drop_from
    // @sace-calls own_return_mode
    fn lower_return(&mut self, value: Option<&Expr>) -> Result<(), JitError> {
        let ret_val = if let Some(sret) = self.sret_ptr {
            let Some(expr) = value else {
                return self.err("aggregate function must return a value");
            };
            let target = self.ret_ty.clone();
            self.lower_agg_into_safe(expr, &target, sret)?;
            if let Some(ty) = self.infer_type(expr) {
                let mode = self.own_return_mode(expr, true);
                self.own_agg_sink(expr, mode, &ty, sret)?;
            }
            self.builder.ins().iconst(types::I64, 0)
        } else {
            let expected_scalar = match self.ret_ty {
                JitType::Scalar(s) => s,
                _ => ClifScalar::Handle,
            };
            let expected = clif_type_of(expected_scalar);
            match value {
                Some(e) => {
                    let (val, _) = self.lower_scalar_expr_hint(e, Some(expected_scalar))?;
                    let actual = self.builder.func.dfg.value_type(val);
                    if actual != expected {
                        return self.err(format!("return type mismatch: expected {expected}, got {actual}"));
                    }
                    let mode = self.own_return_mode(e, true);
                    self.own_scalar_sink(e, mode, val)?
                }
                None => lower_zero_scalar(self.builder, expected_scalar),
            }
        };
        self.emit_ensures(ret_val)?;
        self.own_drop_from(0)?;
        emit_dec_release(self, Some(ret_val))?;
        self.builder.ins().return_(&[ret_val]);
        self.terminated = true;
        Ok(())
    }

    // @sace-calls own_borrow_scalar
    // @sace-calls own_temp_agg
    pub fn lower_stmts(&mut self, stmts: &[Stmt]) -> Result<(), JitError> {
        for stmt in stmts {
            if self.terminated {
                break;
            }
            match stmt {
                Stmt::Let { name, ty, value, .. } => self.lower_let(name, ty.as_ref(), value)?,
                Stmt::Assign { target, value, .. } => self.lower_assign(target, value)?,
                Stmt::If { cond, then_body, else_body, .. } => {
                    let _ = self.lower_if(cond, then_body, else_body, &mut BranchSink::Stmt)?;
                }
                Stmt::While { cond, body, .. } => self.lower_while(cond, body)?,
                Stmt::ForRange { var, start, end, body, .. } => self.lower_for_range(var, start, end, body)?,
                Stmt::Break(_) => self.lower_loop_exit(true)?,
                Stmt::Continue(_) => self.lower_loop_exit(false)?,
                Stmt::Match { scrutinee, arms, .. } => {
                    let _ = self.lower_match(scrutinee, arms, &mut BranchSink::Stmt)?;
                }
                Stmt::Return { value, .. } => self.lower_return(value.as_ref())?,
                Stmt::Expr { expr, .. } => match self.expr_aggregate_kind(expr) {
                    Some(kind) => {
                        let _ = self.own_temp_agg(expr, &kind)?;
                    }
                    None => {
                        let (val, _) = self.lower_scalar_expr(expr)?;
                        let _ = self.own_borrow_scalar(expr, val)?;
                    }
                },
            }
        }
        self.fill_unreachable_tail();
        Ok(())
    }

    // @sace-calls note_local_type
    // @sace-calls own_drop_from
    // @sace-calls own_register_local
    // @sace-calls own_scope_push
    pub fn lower_body(&mut self, f: &FnDecl, block_params: &[Value]) -> Result<(), JitError> {
        self.own_scope_push();
        for (idx, p) in f.sig.params.iter().enumerate() {
            let jty = jit_type_of(&p.ty, self.env.units, self.env.records, self.env.choices);
            let is_edit = p.mode == ParamMode::Edit;
            let is_take = p.mode == ParamMode::Take;
            let slot = match jty {
                kind if is_take && !matches!(kind, JitType::Scalar(_)) => {
                    let size = self.agg_size(&kind);
                    let (stack_slot, dst) = self.alloc_record_slot(size);
                    copy_slot_bytes(self.builder, block_params[idx], dst, size);
                    agg_local(kind, SlotAddr::Stack(stack_slot))
                }
                other => {
                    let var_ty = match &other {
                        JitType::Scalar(s) if !is_edit => clif_type_of(*s),
                        _ => self.env.ptr_ty,
                    };
                    let var = self.builder.declare_var(var_ty);
                    self.builder.def_var(var, block_params[idx]);
                    if is_edit && type_may_contain_decimal(&p.ty, self.env) {
                        self.edit_dec_params.push((var, other.clone()));
                    }
                    match other {
                        JitType::Scalar(ty) if is_edit => LocalSlot::EditScalar { ptr_var: var, ty },
                        JitType::Scalar(ty) => LocalSlot::Scalar { var, ty },
                        agg => agg_local(agg, SlotAddr::Ptr(var)),
                    }
                }
            };
            self.locals.insert(p.name.clone(), slot);
            self.note_local_type(&p.name, Some(p.ty.clone()));
            if is_take {
                self.own_register_local(&p.name, &p.ty)?;
            }
        }
        self.param_locals = self.locals.clone();
        self.emit_requires()?;
        self.capture_old_snapshots()?;
        self.lower_stmts(&f.body)?;
        if !self.terminated {
            let zero = match self.ret_ty {
                JitType::Scalar(s) => lower_zero_scalar(self.builder, s),
                _ => self.builder.ins().iconst(types::I64, 0),
            };
            self.emit_ensures(zero)?;
            self.own_drop_from(0)?;
            emit_dec_release(self, None)?;
            self.builder.ins().return_(&[zero]);
        }
        Ok(())
    }
}

pub fn lower_function<M: ClifModule>(
    func: &mut Function,
    fn_ctx: &mut FunctionBuilderContext,
    jit_module: &mut M,
    env: &LowerEnv<'_>,
    builtins: &mut BuiltinCache,
    f: &FnDecl,
    ret_ty: JitType,
) -> Result<(), JitError> {
    let mut builder = FunctionBuilder::new(func, fn_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let block_params: Vec<Value> = builder.block_params(entry).to_vec();
    let returns_agg = matches!(ret_ty, JitType::Record(_) | JitType::Choice(_) | JitType::Array(..));
    let dec_mode = dec_frame_mode(f, &ret_ty, env);
    let dec_mark = emit_dec_mark(&f.sig.name, dec_mode, &mut builder, jit_module, builtins)?;
    let mut lowerer = FnLowerer {
        fn_name: &f.sig.name, builder: &mut builder, jit_module, env, builtins,
        locals: BTreeMap::new(), ret_ty, dec_mode, dec_mark, edit_dec_params: Vec::new(),
        contracts: &f.contracts, param_locals: BTreeMap::new(), old_slots: BTreeMap::new(),
        in_old_capture: false, terminated: false, loop_stack: Vec::new(),
        local_types: BTreeMap::new(), own_scopes: Vec::new(), own_loop_depths: Vec::new(),
        sret_ptr: returns_agg.then(|| block_params[f.sig.params.len()]),
    };
    lowerer.lower_body(f, &block_params)?;
    builder.finalize(env.frontend_config);
    Ok(())
}
