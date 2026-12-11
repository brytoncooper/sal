//! Record field access, record/choice argument passing, and function/builtin call lowering.

use super::checked::ClifTargetMode;
use super::choice::{copy_slot_bytes, offset_ptr};
use super::lower::{FnLowerer, LocalSlot, RecordLayout};
use super::numeric::narrow_i64_to_scalar;
use super::{ClifScalar, JitError, JitType, clif_type_of, jit_type_of, scalar_of_type_expr};
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use cranelift_frontend::Variable;
use cranelift_module::Module as ClifModule;
use sal_core::builtins::lookup_builtin;
use sal_core::ast::{CallArg, Expr, ParamMode};
use sal_core::checker::builtin_fn_sig;
use sal_core::numeric::IntWidth;

/// Runtime externs whose sticky trap flag must be checked after an AOT call.
const TRAPPING_EXTERNS: &[&str] =
    &["sal_rt_bytes_get", "sal_rt_list_get", "sal_rt_map_get", "sal_rt_pool_get", "sal_rt_str_byte_at", "sal_rt_str_slice"];

/// Untyped (legacy `Int` handle) builtins that can trap (out of range, empty, missing key).
const TRAPPING_BUILTINS: &[&str] = &[
    "bytesGet", "listGet", "mapGet", "mapKeyAt", "mapValAt", "poolGet", "queuePeek", "queuePop", "setGetAt", "stringByteAt",
    "stringSlice",
];

/// True when `arg` moves a place (`take x`, `take x.f`) whose source is nulled after the call;
/// any other operand of a `take` parameter is an owned copy built before the call.
fn moves_place(arg: &CallArg) -> bool {
    arg.mode == ParamMode::Take && arg.expr.place_path().is_some()
}

/// Stores the fields of record constructor `callee` into `base`. Each owned field stays guarded
/// until its later siblings are lowered, so their early exit (`try`) drops it.
// @sace-calls own_guard_field
// @sace-calls own_release
fn store_record_fields<M: ClifModule>(
    lowerer: &mut FnLowerer<'_, '_, '_, M>,
    callee: &str,
    layout: &RecordLayout,
    args: &[CallArg],
    base: Value,
) -> Result<(), JitError> {
    let Some(decl) = lowerer.env.record_decls.get(callee).cloned() else {
        return lowerer.err(format!("unknown record `{callee}`"));
    };
    let mut guards = Vec::new();
    for (idx, arg) in args.iter().enumerate() {
        let fname = match arg.name.as_deref() {
            Some(n) => n,
            None => match decl.fields.get(idx) {
                Some(f) => f.name.as_str(),
                None => return lowerer.err(format!("too many fields for record `{callee}`")),
            },
        };
        let Some(field) = layout.field_offsets.get(fname) else {
            return lowerer.err(format!("record `{callee}` has no field `{fname}`"));
        };
        lowerer.store_field_value(callee, fname, field.offset, &field.kind, arg, base)?;
        if idx + 1 < args.len()
            && let Some(ty) = decl.fields.iter().find(|f| f.name == fname).map(|f| f.ty.clone())
        {
            guards.extend(lowerer.own_guard_field(&ty, base, field.offset)?);
        }
    }
    lowerer.own_release(&guards);
    Ok(())
}

/// Lowers one call operand. A `take` parameter receives an owned value: a moved place, or a
/// deep copy of anything else (never a pointer into a temporary its scope will drop).
// @sace-calls infer_type
// @sace-calls moves_place
// @sace-calls own_agg_sink
// @sace-calls own_borrow_scalar
// @sace-calls own_scalar_sink
// @sace-calls own_temp_agg
fn lower_call_arg<M: ClifModule>(
    lowerer: &mut FnLowerer<'_, '_, '_, M>,
    arg: &CallArg,
    param_ty: &JitType,
    param_mode: ParamMode,
    writebacks: &mut Vec<(Variable, ClifScalar, Value)>,
) -> Result<Value, JitError> {
    if let JitType::Scalar(s) = param_ty {
        if param_mode != ParamMode::Edit {
            let val = lowerer.lower_scalar_expr_hint(&arg.expr, Some(*s))?.0;
            return if param_mode == ParamMode::Take {
                lowerer.own_scalar_sink(&arg.expr, arg.mode, val)
            } else {
                lowerer.own_borrow_scalar(&arg.expr, val)
            };
        }
        return match &arg.expr {
            Expr::Var(vname, _) => match lowerer.locals.get(vname).cloned() {
                Some(LocalSlot::EditScalar { ptr_var, ty }) if ty == *s => {
                    Ok(lowerer.builder.use_var(ptr_var))
                }
                Some(LocalSlot::Scalar { var, ty }) if ty == *s => {
                    let (_, slot_addr) = lowerer.alloc_record_slot(8);
                    let val = lowerer.builder.use_var(var);
                    lowerer.builder.ins().store(MemFlagsData::trusted(), val, slot_addr, 0);
                    writebacks.push((var, ty, slot_addr));
                    Ok(slot_addr)
                }
                Some(_) => lowerer.err(format!("type mismatch passing {vname} as edit scalar")),
                None => lowerer.err(format!("cannot pass unknown {vname} as edit")),
            },
            Expr::FieldAccess { base, field, .. } => match lowerer.resolve_field_place(base, field, false)? {
                Some((ptr, off, JitType::Scalar(ty))) if ty == *s => Ok(offset_ptr(lowerer.builder, ptr, off)),
                _ => lowerer.err(format!("cannot pass scalar field .{field} as edit")),
            },
            _ => lowerer.err("cannot pass non-place scalar expression as edit"),
        };
    }
    let direct = param_mode != ParamMode::Take || moves_place(arg);
    if direct && let Expr::Var(vname, _) = &arg.expr {
        match (param_ty, lowerer.locals.get(vname).cloned()) {
            (JitType::Record(exp), Some(LocalSlot::Record { rec_name, addr })) if rec_name == *exp => {
                return Ok(lowerer.record_addr_val(&addr));
            }
            (JitType::Choice(exp), Some(LocalSlot::Choice { choice_name, addr })) if choice_name == *exp => {
                return Ok(lowerer.record_addr_val(&addr));
            }
            (JitType::Array(..), Some(LocalSlot::Array { ty, addr })) if ty == *param_ty => {
                return Ok(lowerer.record_addr_val(&addr));
            }
            _ => {}
        }
    }
    if direct && let Expr::FieldAccess { base, field, .. } = &arg.expr {
        let allow_temp = param_mode != ParamMode::Edit;
        if let Some((ptr, off, kind)) = lowerer.resolve_field_place(base, field, allow_temp)?
            && kind == *param_ty
        {
            return Ok(offset_ptr(lowerer.builder, ptr, off));
        }
        if param_mode == ParamMode::Edit {
            return lowerer.err(format!("cannot pass field `.{field}` as `edit`"));
        }
    }
    if param_mode == ParamMode::Edit {
        return lowerer.err("cannot pass non-place aggregate expression as `edit`");
    }
    if param_mode != ParamMode::Take {
        return lowerer.own_temp_agg(&arg.expr, param_ty);
    }
    let (_, addr) = lowerer.alloc_record_slot(lowerer.agg_size(param_ty));
    lowerer.lower_agg_into(&arg.expr, param_ty, addr)?;
    if let Some(ty) = lowerer.infer_type(&arg.expr) {
        lowerer.own_agg_sink(&arg.expr, arg.mode, &ty, addr)?;
    }
    Ok(addr)
}

impl<'a, 'b, 'c, M: ClifModule> FnLowerer<'a, 'b, 'c, M> {
    /// Stores constructor operand `arg` (an owning sink: borrowed boxes are cloned, `take`
    /// operands moved) into field `field_name` at `base + offset`.
    // @sace-calls infer_type
    // @sace-calls own_agg_sink
    // @sace-calls own_scalar_sink
    pub fn store_field_value(
        &mut self,
        owner: &str,
        field_name: &str,
        offset: i32,
        kind: &JitType,
        arg: &CallArg,
        base: Value,
    ) -> Result<(), JitError> {
        let expr = &arg.expr;
        if let JitType::Scalar(scalar) = kind {
            let (val, _) = self.lower_scalar_expr_hint(expr, Some(*scalar))?;
            let actual = self.builder.func.dfg.value_type(val);
            if actual != clif_type_of(*scalar) {
                return self.err(format!("field `{owner}.{field_name}` expects {scalar:?}, got {actual}"));
            }
            let val = self.own_scalar_sink(expr, arg.mode, val)?;
            self.builder.ins().store(MemFlagsData::trusted(), val, base, offset);
            return Ok(());
        }
        let sub_dst = offset_ptr(self.builder, base, offset);
        self.lower_agg_into(expr, kind, sub_dst)?;
        match self.infer_type(expr) {
            Some(ty) => self.own_agg_sink(expr, arg.mode, &ty, sub_dst),
            None => Ok(()),
        }
    }

    /// Materialize an aggregate RHS into a fresh temp slot first, then copy to `dst`
    /// so self-aliasing (`p = P(a: p.b, b: p.a)`, `b = B(a: b.a, w: b.a.v)`) is always safe.
    pub fn lower_agg_into_safe(&mut self, expr: &Expr, target: &JitType, dst: Value) -> Result<(), JitError> {
        if matches!(target, JitType::Scalar(_)) {
            return self.err("invalid aggregate destination type");
        }
        let size = self.agg_size(target);
        let (_, tmp) = self.alloc_record_slot(size);
        self.lower_agg_into(expr, target, tmp)?;
        copy_slot_bytes(self.builder, tmp, dst, size);
        Ok(())
    }

    // @sace-calls own_temp_agg
    fn resolve_record_addr(
        &mut self,
        expr: &Expr,
        allow_temp: bool,
    ) -> Result<Option<(String, Value, i32)>, JitError> {
        match expr {
            Expr::Var(vname, _) => match self.locals.get(vname).cloned() {
                Some(LocalSlot::Record { rec_name, addr }) => {
                    Ok(Some((rec_name, self.record_addr_val(&addr), 0)))
                }
                _ => Ok(None),
            },
            Expr::FieldAccess { base, field, .. } => {
                let Some((parent_rec, ptr, base_off)) = self.resolve_record_addr(base, allow_temp)?
                else {
                    return Ok(None);
                };
                let Some(f) = self
                    .env
                    .records
                    .get(&parent_rec)
                    .and_then(|l| l.field_offsets.get(field))
                    .cloned()
                else {
                    return Ok(None);
                };
                let JitType::Record(child_rec) = f.kind else {
                    return Ok(None);
                };
                let Some(total_off) = base_off.checked_add(f.offset) else {
                    return self.err("record field offset overflow");
                };
                Ok(Some((child_rec, ptr, total_off)))
            }
            Expr::UnitWrap { expr: inner, .. } if allow_temp => {
                self.resolve_record_addr(inner, true)
            }
            Expr::Old { expr: inner, .. } if allow_temp => {
                if let Some(LocalSlot::Record { rec_name, addr }) =
                    self.old_slots.get(&super::contracts::old_expr_key(expr)).cloned()
                {
                    Ok(Some((rec_name, self.record_addr_val(&addr), 0)))
                } else if self.in_old_capture {
                    self.resolve_record_addr(inner, true)
                } else {
                    Ok(None)
                }
            }
            _ if allow_temp => {
                if let Some(JitType::Record(rec_name)) = self.expr_aggregate_kind(expr) {
                    let tmp = self.own_temp_agg(expr, &JitType::Record(rec_name.clone()))?;
                    return Ok(Some((rec_name, tmp, 0)));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    pub fn resolve_field_place(
        &mut self,
        base: &Expr,
        field: &str,
        allow_temp: bool,
    ) -> Result<Option<(Value, i32, JitType)>, JitError> {
        let Some((rec_name, ptr, base_off)) = self.resolve_record_addr(base, allow_temp)? else {
            return Ok(None);
        };
        let Some(f) = self
            .env
            .records
            .get(&rec_name)
            .and_then(|l| l.field_offsets.get(field))
            .cloned()
        else {
            return Ok(None);
        };
        let Some(total_off) = base_off.checked_add(f.offset) else {
            return self.err("record field offset overflow");
        };
        Ok(Some((ptr, total_off, f.kind)))
    }

    pub fn lower_record_into(
        &mut self,
        expr: &Expr,
        expected: &str,
        dst: Value,
    ) -> Result<(), JitError> {
        if self.lower_agg_common(expr, &JitType::Record(expected.to_string()), dst)? {
            return Ok(());
        }
        match expr {
            Expr::Call { callee, args, .. } if callee == expected => {
                let Some(layout) = self.env.records.get(callee).cloned() else {
                    return self.err(format!("unknown record `{callee}`"));
                };
                store_record_fields(self, callee, &layout, args, dst)
            }
            Expr::Call { callee, args, .. } => {
                if let Some(&sig) = self.env.fn_sigs.get(callee) {
                    let ret =
                        jit_type_of(&sig.ret, self.env.units, self.env.records, self.env.choices);
                    if ret == JitType::Record(expected.to_string()) {
                        let _ = self.lower_fn_call(callee, args, Some(dst))?;
                        return Ok(());
                    }
                }
                self.err(format!("expression does not produce record `{expected}`"))
            }
            Expr::Var(vname, _) => match self.locals.get(vname).cloned() {
                Some(LocalSlot::Record { rec_name, addr }) if rec_name == expected => {
                    let src = self.record_addr_val(&addr);
                    let size = self.env.records.get(&rec_name).map_or(8, |l| l.size_bytes);
                    copy_slot_bytes(self.builder, src, dst, size);
                    Ok(())
                }
                _ => self.err(format!("expected record `{expected}`, got `{vname}`")),
            },
            Expr::FieldAccess { base, field, .. } => {
                match self.resolve_field_place(base, field, true)? {
                    Some((ptr, off, JitType::Record(rec_name))) if rec_name == expected => {
                        let src = offset_ptr(self.builder, ptr, off);
                        let size = self.env.records.get(&rec_name).map_or(8, |l| l.size_bytes);
                        copy_slot_bytes(self.builder, src, dst, size);
                        Ok(())
                    }
                    _ => self.err(format!("field `.{field}` does not produce record `{expected}`")),
                }
            }
            Expr::UnitWrap { expr: inner, .. } => self.lower_record_into(inner, expected, dst),
            Expr::Old { expr: inner, .. } => {
                if let Some(LocalSlot::Record { rec_name, addr }) =
                    self.old_slots.get(&super::contracts::old_expr_key(expr)).cloned()
                {
                    if rec_name != expected {
                        return self.err(format!("expected record `{expected}`, got `{rec_name}`"));
                    }
                    let src = self.record_addr_val(&addr);
                    let size = self.env.records.get(&rec_name).map_or(8, |l| l.size_bytes);
                    copy_slot_bytes(self.builder, src, dst, size);
                    Ok(())
                } else if self.in_old_capture {
                    self.lower_record_into(inner, expected, dst)
                } else {
                    self.err("`old(...)` is only valid inside `ensures` contracts")
                }
            }
            _ => self.err(format!("unsupported `{expected}` record expression")),
        }
    }

    /// A user function, intrinsic or builtin call. Owned `take` operands stay guarded until the
    /// call so a later operand's early exit drops them; moved places are nulled after it.
    // @sace-calls moves_place
    // @sace-calls own_guard
    // @sace-calls own_move_out
    // @sace-calls own_release
    pub fn lower_fn_call(
        &mut self,
        callee: &str,
        args: &[CallArg],
        sret: Option<Value>,
    ) -> Result<(Value, ClifScalar), JitError> {
        if let Some(lowered) = self.lower_intrinsic_call(callee, args, None)? {
            return Ok(lowered);
        }
        if let Some(&func_id) = self.env.func_ids.get(callee) {
            let Some(&sig) = self.env.fn_sigs.get(callee) else {
                return self.err(format!("missing signature for `{callee}`"));
            };
            if args.len() != sig.params.len() {
                return self.err(format!(
                    "`{callee}` expects {} arg(s), got {}",
                    sig.params.len(),
                    args.len()
                ));
            }
            let mut call_vals = Vec::with_capacity(args.len() + usize::from(sret.is_some()));
            let mut writebacks = Vec::new();
            let mut guards = Vec::new();
            for (arg, param) in args.iter().zip(sig.params.iter()) {
                let pty = jit_type_of(&param.ty, self.env.units, self.env.records, self.env.choices);
                let val = lower_call_arg(self, arg, &pty, param.mode, &mut writebacks)?;
                let scalar = matches!(pty, JitType::Scalar(_));
                if param.mode == ParamMode::Take && (scalar || !moves_place(arg)) {
                    guards.extend(self.own_guard(&param.ty, val, scalar)?);
                }
                call_vals.push(val);
            }
            self.own_release(&guards);
            if let Some(s) = sret {
                call_vals.push(s);
            }
            let func_ref = self.jit_module.declare_func_in_func(func_id, self.builder.func);
            let call = self.builder.ins().call(func_ref, &call_vals);
            let ret_scalar = scalar_of_type_expr(&sig.ret, self.env.units);
            let res = self.builder.inst_results(call).first().copied();
            if self.env.mode == ClifTargetMode::Jit || callee.starts_with("sal_rt_dec_") || TRAPPING_EXTERNS.contains(&callee) {
                self.bail_if_arith_error()?;
            }
            if self.env.uses_own {
                for (arg, param) in args.iter().zip(sig.params.iter()) {
                    let is_agg = !matches!(jit_type_of(&param.ty, self.env.units, self.env.records, self.env.choices), JitType::Scalar(_));
                    if param.mode == ParamMode::Take && is_agg && moves_place(arg) {
                        self.own_move_out(&arg.expr)?;
                    }
                }
            }
            for (var, scalar, slot_addr) in writebacks {
                let reloaded = self.builder.ins().load(clif_type_of(scalar), MemFlagsData::trusted(), slot_addr, 0);
                self.builder.def_var(var, reloaded);
            }
            return Ok((
                res.unwrap_or_else(|| self.builder.ins().iconst(types::I64, 0)),
                ret_scalar,
            ));
        }
        if let Some(spec) = lookup_builtin(callee) {
            let bsig = builtin_fn_sig(callee);
            let mut arg_vals = Vec::with_capacity(args.len());
            for (idx, arg) in args.iter().enumerate() {
                let param_hint = bsig
                    .as_ref()
                    .and_then(|s| s.params.get(idx))
                    .map(|p| scalar_of_type_expr(&p.ty, self.env.units));
                arg_vals.push(self.lower_scalar_expr_hint(&arg.expr, param_hint)?);
            }
            let raw = self.builtins.lower_builtin_call(
                self.fn_name,
                callee,
                spec,
                &arg_vals,
                self.builder,
                self.jit_module,
            )?;
            if callee.starts_with("decimal") || TRAPPING_BUILTINS.contains(&callee) {
                self.bail_if_arith_error()?;
            }
            let ret_scalar = bsig.map_or(ClifScalar::Int(IntWidth::Int64), |s| {
                scalar_of_type_expr(&s.ret, self.env.units)
            });
            let val = narrow_i64_to_scalar(self.builder, raw, ret_scalar);
            return Ok((val, ret_scalar));
        }
        self.err(format!("unknown call target `{callee}`"))
    }
}
