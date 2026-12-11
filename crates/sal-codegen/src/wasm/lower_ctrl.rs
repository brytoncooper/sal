//! SAL statement, control-flow, `match` (scalar and nested `Choice`), and
//! function-exit/prologue lowering to WebAssembly 1.0.

use super::decimal::emit_dec_frame_release;
use super::encode::{CodeBuf, RawFuncBody, SP_GLOBAL_IDX, STACK_INIT_BYTES, ValType};
use super::control::WasmSink;
use super::lower::{Binding, MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, emit_zero_val, wasm_val_type};
use super::{AggKind, RetShape, WasmError, WasmType};
use sal_core::ast::{Expr, MatchArm, Pattern, Stmt};
use std::collections::BTreeSet;

impl<'a> WasmEmitter<'a> {
    pub fn emit_exit(&mut self, value: Option<&Expr>) -> Result<(), WasmError> {
        match self.ret_shape.clone() {
            RetShape::Void => {
                if let Some(expr) = value
                    && !matches!(expr, Expr::Var(name, _) if name == "Unit")
                {
                    self.emit_expr_stmt(expr)?;
                }
                self.emit_wasm_ensures(None)?;
                emit_dec_frame_release(self, None)?;
                self.restore_stack();
                self.code.ret();
            }
            RetShape::Scalar(expected) => {
                match value {
                    Some(expr) => {
                        let got = self.emit_expr_hint(expr, Some(expected))?;
                        if wasm_val_type(got) != wasm_val_type(expected) {
                            return self.fail("return expression type does not match signature");
                        }
                    }
                    None => emit_zero_val(&mut self.code, wasm_val_type(expected)),
                }
                if self.has_wasm_ensures() || self.dec_mark.is_some() {
                    let ret_tmp = self.fresh_local(wasm_val_type(expected));
                    self.code.local_set(ret_tmp);
                    self.emit_wasm_ensures(Some(Binding::Scalar { idx: ret_tmp, scalar: expected }))?;
                    emit_dec_frame_release(self, Some(ret_tmp))?;
                    self.restore_stack();
                    self.code.local_get(ret_tmp);
                } else {
                    self.restore_stack();
                }
                self.code.ret();
            }
            RetShape::Sret(kind) => {
                let Some(sret_idx) = self.sret_local else {
                    return self.fail("missing sret pointer for aggregate return");
                };
                let Some(expr) = value else {
                    return self.fail("aggregate-returning function must return a value");
                };
                let dst = MemLoc::PtrLocal { idx: sret_idx, offset: 0 };
                self.emit_agg_into_safe(expr, &kind, &dst)?;
                self.emit_wasm_ensures(Some(Binding::Aggregate { kind, loc: dst }))?;
                emit_dec_frame_release(self, None)?;
                self.restore_stack();
                self.code.ret();
            }
        }
        Ok(())
    }

    pub fn emit_if(
        &mut self,
        cond: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        sink: &mut WasmSink,
    ) -> Result<(), WasmError> {
        let _ = self.emit_expr(cond)?;
        self.code.i64_const(0);
        self.code.op(0x52);
        self.code.if_void();
        // @sace-calls emit_arm
        self.emit_arm(then_body, sink)?;
        if !else_body.is_empty() || sink.yields_value() {
            self.code.else_();
            self.emit_arm(else_body, sink)?;
        }
        self.code.end();
        Ok(())
    }

    pub fn emit_while(&mut self, cond: &Expr, body: &[Stmt]) -> Result<(), WasmError> {
        self.code.block_void();
        let exit = self.code.depth();
        self.code.loop_void();
        let head = self.code.depth();
        let _ = self.emit_expr(cond)?;
        self.code.op(0x50);
        self.code.br_if(1);
        let saved = self.bindings.clone();
        self.loop_stack.push((exit, head));
        let res = self.emit_block(body);
        self.loop_stack.pop();
        self.bindings = saved;
        res?;
        self.code.br(0);
        self.code.end();
        self.code.end();
        Ok(())
    }

    pub fn emit_choice_match(
        &mut self,
        scrutinee: &Expr,
        choice_name: &str,
        arms: &[MatchArm],
        sink: &mut WasmSink,
    ) -> Result<(), WasmError> {
        let kind = AggKind::Choice(choice_name.to_string());
        let size = self.env.agg_byte_len(&kind)?;
        let scrut_copy = MemLoc::Frame(self.reserve_frame(size)?);
        self.emit_agg_into(scrutinee, &kind, &scrut_copy)?;
        let tag_off = self.push_loc_base(&scrut_copy, 0)?;
        self.code.load_val(ValType::I64, tag_off);
        let tag_local = self.fresh_local(ValType::I64);
        self.code.local_set(tag_local);
        self.code.block_void();

        for arm in arms {
            match &arm.pattern {
                Pattern::Wildcard => {
                    self.emit_arm(&arm.body, sink)?;
                    self.code.br(0);
                    break;
                }
                Pattern::Variant { name, bindings } => {
                    let Some(variant) = self
                        .env
                        .choices
                        .get(choice_name)
                        .and_then(|c| c.variants.iter().find(|v| v.name == *name))
                        .cloned()
                    else {
                        return self.fail(format!("unknown variant `{name}` in `{choice_name}`"));
                    };
                    if bindings.len() != variant.order.len() {
                        return self.fail(format!(
                            "pattern `{name}` binds {} field(s), expected {}",
                            bindings.len(),
                            variant.order.len()
                        ));
                    }
                    self.code.local_get(tag_local);
                    self.code.i64_const(variant.tag);
                    self.code.op(0x51);
                    self.code.if_void();
                    let saved = self.bindings.clone();
                    for (bname, (_, slot)) in bindings.iter().zip(variant.order.iter()) {
                        if bname == "_" {
                            continue;
                        }
                        let field_loc = scrut_copy.add_offset(slot.offset);
                        match &slot.ty {
                            WasmType::Scalar(scalar) => {
                                let off = self.push_loc_base(&field_loc, 0)?;
                                let vty = wasm_val_type(*scalar);
                                self.code.load_val(vty, off);
                                let idx = self.fresh_local(vty);
                                self.code.local_set(idx);
                                self.bindings.insert(
                                    bname.clone(),
                                    Binding::Scalar { idx, scalar: *scalar },
                                );
                            }
                            WasmType::Agg(sub_kind) => {
                                self.bindings.insert(
                                    bname.clone(),
                                    Binding::Aggregate { kind: sub_kind.clone(), loc: field_loc },
                                );
                            }
                        }
                    }
                    let res = self.emit_arm(&arm.body, sink);
                    self.bindings = saved;
                    res?;
                    self.code.br(1);
                    self.code.end();
                }
                Pattern::Int(_) | Pattern::Bool(_) => {
                    return self.fail("scalar pattern cannot match choice scrutinee");
                }
            }
        }
        if sink.yields_value() {
            self.code.unreachable();
        }
        self.code.end();
        Ok(())
    }

    pub fn emit_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], sink: &mut WasmSink) -> Result<(), WasmError> {
        if let Some(WasmType::Agg(AggKind::Choice(choice_name))) = self.infer_expr_type(scrutinee) {
            return self.emit_choice_match(scrutinee, &choice_name, arms, sink);
        }
        let discr_scalar = self.emit_expr(scrutinee)?;
        let discr_vty = wasm_val_type(discr_scalar);
        if !matches!(discr_vty, ValType::I32 | ValType::I64) {
            return self.fail("`match` scrutinee must be an integer, Bool, or Choice in WebAssembly 1.0");
        }
        let discr_local = self.fresh_local(discr_vty);
        self.code.local_set(discr_local);
        self.code.block_void();

        for arm in arms {
            match &arm.pattern {
                Pattern::Wildcard => {
                    self.emit_arm(&arm.body, sink)?;
                    self.code.br(0);
                    break;
                }
                Pattern::Int(n) => {
                    let in_range = match discr_scalar {
                        WasmScalar::Int(w) => w.in_range(*n),
                        _ => true,
                    };
                    if in_range {
                        self.code.local_get(discr_local);
                        if discr_vty == ValType::I32 {
                            self.code.i32_const(*n as i32);
                            self.code.op(0x46);
                        } else {
                            self.code.i64_const(*n as i64);
                            self.code.op(0x51);
                        }
                    } else {
                        self.code.i32_const(0);
                    }
                    self.code.if_void();
                    let saved = self.bindings.clone();
                    let res = self.emit_arm(&arm.body, sink);
                    self.bindings = saved;
                    res?;
                    self.code.br(1);
                    self.code.end();
                }
                Pattern::Bool(b) => {
                    self.code.local_get(discr_local);
                    if discr_vty == ValType::I32 {
                        self.code.i32_const(i32::from(*b));
                        self.code.op(0x46);
                    } else {
                        self.code.i64_const(i64::from(*b));
                        self.code.op(0x51);
                    }
                    self.code.if_void();
                    let saved = self.bindings.clone();
                    let res = self.emit_arm(&arm.body, sink);
                    self.bindings = saved;
                    res?;
                    self.code.br(1);
                    self.code.end();
                }
                Pattern::Variant { name, .. } => {
                    return self.fail(format!("variant pattern `{name}` requires a Choice scrutinee"));
                }
            }
        }
        if sink.yields_value() {
            self.code.unreachable();
        }
        self.code.end();
        Ok(())
    }

    pub fn emit_expr_stmt(&mut self, expr: &Expr) -> Result<(), WasmError> {
        match expr {
            Expr::If { cond, then_body, else_body, .. } => {
                return self.emit_if(cond, then_body, else_body, &mut WasmSink::Stmt);
            }
            Expr::Match { scrutinee, arms, .. } => return self.emit_match(scrutinee, arms, &mut WasmSink::Stmt),
            _ => {}
        }
        if let Expr::Call { callee, args, .. } = expr {
            let ret = self
                .env
                .fns
                .get(callee)
                .map(|d| d.ret.clone())
                .or_else(|| self.env.extern_fns.get(callee).map(|e| e.ret.clone()));
            if let Some(ret) = ret {
                match ret {
                    RetShape::Void => {
                        let _ = self.emit_invoke(callee, args, None)?;
                        return Ok(());
                    }
                    RetShape::Sret(kind) => {
                        let size = self.env.agg_byte_len(&kind)?;
                        let loc = MemLoc::Frame(self.reserve_frame(size)?);
                        let _ = self.emit_invoke(callee, args, Some(&loc))?;
                        return Ok(());
                    }
                    RetShape::Scalar(_) => {}
                }
            }
        }
        // A discarded aggregate value (record / choice / array) is still evaluated, into scratch.
        if let Some(WasmType::Agg(kind)) = self.infer_expr_type(expr) {
            let loc = MemLoc::Frame(self.reserve_frame(self.env.agg_byte_len(&kind)?)?);
            return self.emit_agg_into(expr, &kind, &loc);
        }
        let _ = self.emit_expr(expr)?;
        self.code.drop_();
        Ok(())
    }

    pub fn emit_block(&mut self, stmts: &[Stmt]) -> Result<(), WasmError> {
        for stmt in stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => self.emit_binding(name, ty.as_ref(), value)?,
                Stmt::Assign { target, value, .. } => self.emit_mutation(target, value)?,
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.emit_if(cond, then_body, else_body, &mut WasmSink::Stmt)?;
                }
                Stmt::While { cond, body, .. } => self.emit_while(cond, body)?,
                // @sace-calls emit_for_range
                Stmt::ForRange { var, start, end, body, .. } => self.emit_for_range(var, start, end, body)?,
                // @sace-calls emit_loop_exit
                Stmt::Break(_) => self.emit_loop_exit(true)?,
                Stmt::Continue(_) => self.emit_loop_exit(false)?,
                Stmt::Match { scrutinee, arms, .. } => self.emit_match(scrutinee, arms, &mut WasmSink::Stmt)?,
                Stmt::Return { value, .. } => self.emit_exit(value.as_ref())?,
                Stmt::Expr { expr, .. } => self.emit_expr_stmt(expr)?,
            }
        }
        Ok(())
    }

    pub fn emit_body(mut self, body: &[Stmt]) -> Result<(RawFuncBody, BTreeSet<String>), WasmError> {
        self.emit_wasm_requires()?;
        self.capture_wasm_old_snapshots()?;
        self.emit_block(body)?;
        if matches!(self.ret_shape, RetShape::Void) {
            self.emit_wasm_ensures(None)?;
        }
        emit_dec_frame_release(&mut self, None)?;
        self.restore_stack();
        if let RetShape::Scalar(scalar) = self.ret_shape {
            emit_zero_val(&mut self.code, wasm_val_type(scalar));
        }

        let mut prologue = CodeBuf::new();
        if 0 < self.frame_used {
            let frame_size = (self.frame_used + 15) & !15;
            if (STACK_INIT_BYTES as u32) < frame_size {
                return self.fail("stack frame exceeds 64 KiB WebAssembly stack capacity");
            }
            let Some(saved) = self.saved_sp else {
                return self.fail("missing saved stack pointer for stack frame prologue");
            };
            let Some(fp) = self.frame_ptr else {
                return self.fail("missing frame pointer for stack frame prologue");
            };
            prologue.global_get(SP_GLOBAL_IDX);
            prologue.local_set(saved);
            prologue.local_get(saved);
            prologue.i32_const(frame_size as i32);
            prologue.op(0x6B);
            prologue.local_set(fp);
            prologue.local_get(fp);
            prologue.global_set(SP_GLOBAL_IDX);
        } else if self.used_restore
            && let Some(saved) = self.saved_sp
        {
            prologue.global_get(SP_GLOBAL_IDX);
            prologue.local_set(saved);
        }
        if let Some(mark) = self.dec_mark {
            self.used_imports.insert("sal_rt_dec_mark".to_string());
            prologue.call_import("sal_rt_dec_mark");
            prologue.local_set(mark);
        }
        self.code.prepend(prologue);

        let mut locals: Vec<(u32, ValType)> = Vec::new();
        for ty in self.extra_locals {
            if let Some(last) = locals.last_mut()
                && last.1 == ty
            {
                last.0 += 1;
                continue;
            }
            locals.push((1, ty));
        }
        Ok((RawFuncBody { locals, code: self.code }, self.used_imports))
    }
}
