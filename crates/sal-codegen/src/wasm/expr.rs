//! SAL expression, operator, builtin, and function-call lowering to WebAssembly 1.0 instructions.

use super::checked::{emit_checked_wasm_int_binop, emit_checked_wasm_int_neg};
use super::decimal::{
    decimal_builtin_spec, emit_check_arith_error, emit_dec_binop, emit_dec_from_i128, emit_dec_neg,
    emit_dec_str_lit,
};
use super::encode::ValType;
use super::lower::{MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, emit_checked_wasm_cast, emit_float_binop, wasm_val_type};
use super::{RetShape, WasmError, WasmType};
use crate::jit::checked::is_float_lit_expr;
use sal_core::ast::{BinOp, CallArg, Expr, Param, ParamMode, UnaryOp};
use sal_core::numeric::IntWidth;

fn infer_wasm_scalar(emitter: &WasmEmitter<'_>, expr: &Expr) -> Option<WasmScalar> {
    match emitter.infer_expr_type(expr) {
        Some(WasmType::Scalar(s)) => Some(s),
        _ => None,
    }
}

fn emit_binary_expr(
    emitter: &mut WasmEmitter<'_>,
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    hint: Option<WasmScalar>,
) -> Result<WasmScalar, WasmError> {
    if op.is_bitwise() {
        // @sace-calls emit_bitwise_op
        return emitter.emit_bitwise_op(op, lhs, rhs, hint);
    }
    if matches!(op, BinOp::And | BinOp::Or) {
        let _ = emitter.emit_expr(lhs)?;
        emitter.code.i64_const(0);
        emitter.code.op(0x52);
        emitter.code.if_i64();
        if matches!(op, BinOp::And) {
            let _ = emitter.emit_expr(rhs)?;
            emitter.code.i64_const(0);
            emitter.code.op(0x52);
            emitter.code.op(0xAD);
            emitter.code.else_();
            emitter.code.i64_const(0);
        } else {
            emitter.code.i64_const(1);
            emitter.code.else_();
            let _ = emitter.emit_expr(rhs)?;
            emitter.code.i64_const(0);
            emitter.code.op(0x52);
            emitter.code.op(0xAD);
        }
        emitter.code.end();
        return Ok(WasmScalar::Bool);
    }
    let op_hint = if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) {
        hint
    } else {
        None
    };
    let (lt, rt) = if op_hint.is_none() && lhs.is_untyped_numeric() && !rhs.is_untyped_numeric() {
        let inferred = infer_wasm_scalar(emitter, rhs);
        let lt = emitter.emit_expr_hint(lhs, inferred)?;
        let rt = emitter.emit_expr_hint(rhs, Some(lt))?;
        (lt, rt)
    } else {
        let lt = emitter.emit_expr_hint(lhs, op_hint)?;
        let rt = emitter.emit_expr_hint(rhs, Some(lt))?;
        (lt, rt)
    };
    if wasm_val_type(lt) != wasm_val_type(rt) {
        return emitter.fail(format!("mismatched operand types for `{op}`"));
    }
    let res = match lt {
        WasmScalar::Decimal => emit_dec_binop(emitter, op),
        WasmScalar::Int(w) => emit_checked_wasm_int_binop(emitter, op, w),
        WasmScalar::Bool => emit_checked_wasm_int_binop(emitter, op, IntWidth::Int64),
        WasmScalar::F32 => emit_float_binop(&mut emitter.code, op, true),
        WasmScalar::F64 => emit_float_binop(&mut emitter.code, op, false),
    };
    res.map_err(|m| WasmError::Lower {
        function: emitter.fn_name.to_string(),
        message: m.to_string(),
    })
}

pub fn emit_unary_expr(
    emitter: &mut WasmEmitter<'_>,
    op: UnaryOp,
    expr: &Expr,
    hint: Option<WasmScalar>,
) -> Result<WasmScalar, WasmError> {
    if matches!(op, UnaryOp::BitNot) {
        // @sace-calls emit_bit_not
        return emitter.emit_bit_not(expr, hint);
    }
    if matches!(op, UnaryOp::Neg) {
        if let Expr::IntLit(n, _) = expr {
            let neg_val = n.checked_neg().ok_or_else(|| WasmError::Lower {
                function: emitter.fn_name.to_string(),
                message: "negating integer literal overflows".to_string(),
            })?;
            if hint == Some(WasmScalar::Decimal) {
                emit_dec_from_i128(emitter, neg_val, 0);
                return Ok(WasmScalar::Decimal);
            }
            if hint.is_none() || matches!(hint, Some(WasmScalar::Int(_))) {
                let w = match hint {
                    Some(WasmScalar::Int(w)) => w,
                    _ => IntWidth::Int64,
                };
                if !w.in_range(neg_val) {
                    return emitter.fail(format!("integer literal `{neg_val}` is out of range for `{w:?}`"));
                }
                if w.bit_width() <= 32 {
                    emitter.code.i32_const(neg_val as i32);
                } else {
                    emitter.code.i64_const(neg_val as i64);
                }
                return Ok(WasmScalar::Int(w));
            }
        }
        if let Expr::FloatLit(_, raw, _) = expr
            && hint == Some(WasmScalar::Decimal)
        {
            emit_dec_str_lit(emitter, raw, true);
            return Ok(WasmScalar::Decimal);
        }
    }
    let scalar = emitter.emit_expr_hint(expr, hint)?;
    match (op, scalar) {
        (UnaryOp::Neg, WasmScalar::Decimal) => {
            emit_dec_neg(emitter);
            Ok(WasmScalar::Decimal)
        }
        (UnaryOp::Neg, WasmScalar::Int(w)) => emit_checked_wasm_int_neg(emitter, w).map_err(|m| {
            WasmError::Lower {
                function: emitter.fn_name.to_string(),
                message: m.to_string(),
            }
        }),
        (UnaryOp::Neg, WasmScalar::F32) => {
            emitter.code.op(0x8C);
            Ok(WasmScalar::F32)
        }
        (UnaryOp::Neg, WasmScalar::F64) => {
            emitter.code.op(0x9A);
            Ok(WasmScalar::F64)
        }
        (UnaryOp::Not, WasmScalar::Bool | WasmScalar::Int(_)) => {
            emitter.code.op(if wasm_val_type(scalar) == ValType::I32 { 0x45 } else { 0x50 });
            emitter.code.op(0xAD);
            Ok(WasmScalar::Bool)
        }
        _ => emitter.fail("unsupported unary operand type in WASM"),
    }
}

impl<'a> WasmEmitter<'a> {
        pub fn emit_call_args(
        &mut self,
        callee: &str,
        params: &[Param],
        args: &[CallArg],
        bool_as_i32: bool,
    ) -> Result<Vec<(u32, u32, WasmScalar)>, WasmError> {
        if args.len() != params.len() {
            return self.fail(format!("arity mismatch calling `{callee}`"));
        }
        let mut writebacks = Vec::new();
        for (arg, param) in args.iter().zip(params.iter()) {
            if let Some(agg_kind) = self.env.lookup_agg(&param.ty) {
                let (ty, loc) = if param.mode == ParamMode::Edit || arg.mode == ParamMode::Edit {
                    self.resolve_lvalue_place(&arg.expr)?
                } else {
                    self.resolve_rvalue_or_place(&arg.expr)?
                };
                if ty != WasmType::Agg(agg_kind) {
                    return self.fail(format!("aggregate argument mismatch calling `{callee}`"));
                }
                self.push_mem_addr(&loc)?;
            } else if param.mode == ParamMode::Edit {
                let p_hint = self.env.scalar_kind(&param.ty);
                self.emit_edit_scalar_arg(callee, &arg.expr, p_hint, &mut writebacks)?;
            } else {
                let p_hint = self.env.scalar_kind(&param.ty);
                let got = self.emit_expr_hint(&arg.expr, p_hint)?;
                if let Some(exp) = p_hint
                    && wasm_val_type(got) != wasm_val_type(exp)
                {
                    return self.fail(format!("argument type mismatch calling `{callee}`"));
                }
                if bool_as_i32 && p_hint == Some(WasmScalar::Bool) {
                    self.code.i64_const(0);
                    self.code.op(0x52);
                }
            }
        }
        Ok(writebacks)
    }

        pub fn emit_invoke(
        &mut self,
        callee: &str,
        args: &[CallArg],
        sret: Option<&MemLoc>,
    ) -> Result<Option<WasmScalar>, WasmError> {
        // @sace-calls emit_intrinsic_call
        if let Some(scalar) = self.emit_intrinsic_call(callee, args, None)? {
            return Ok(Some(scalar));
        }
        // @sace-calls emit_hash_builtin
        if let Some(scalar) = self.emit_hash_builtin(callee, args)? {
            return Ok(Some(scalar));
        }
        if let Some(target) = self.env.fns.get(callee).cloned() {
            let writebacks = self.emit_call_args(callee, &target.decl.sig.params, args, false)?;
            if let Some(dst) = sret {
                self.push_mem_addr(dst)?;
            }
            self.code.call_defined(target.defined_idx);
            self.emit_scalar_writebacks(&writebacks)?;
            return Ok(match target.ret {
                RetShape::Scalar(scalar) => Some(scalar),
                RetShape::Void | RetShape::Sret(_) => None,
            });
        }
        if let Some(spec) = decimal_builtin_spec(callee) {
            if args.len() != spec.params.len() {
                return self.fail(format!("arity mismatch calling `{callee}`"));
            }
            for (arg, &p_scalar) in args.iter().zip(spec.params.iter()) {
                let got = self.emit_expr_hint(&arg.expr, Some(p_scalar))?;
                if wasm_val_type(got) != wasm_val_type(p_scalar) {
                    return self.fail(format!("argument type mismatch calling `{callee}`"));
                }
            }
            self.call_rt(spec.symbol);
            if spec.fallible {
                emit_check_arith_error(self);
            }
            return Ok(Some(spec.ret));
        }
        if let Some(ext) = self.env.extern_fns.get(callee).cloned() {
            let writebacks = self.emit_call_args(callee, &ext.sig.params, args, true)?;
            if let Some(dst) = sret {
                self.push_mem_addr(dst)?;
            }
            self.call_rt(callee);
            if ext.ret == RetShape::Scalar(WasmScalar::Bool) {
                self.code.i32_const(0);
                self.code.op(0x47);
                self.code.op(0xAD);
            }
            self.emit_scalar_writebacks(&writebacks)?;
            return Ok(match ext.ret {
                RetShape::Scalar(scalar) => Some(scalar),
                RetShape::Void | RetShape::Sret(_) => None,
            });
        }
        self.fail(format!("unknown call target `{callee}`"))
    }

    pub fn emit_expr(&mut self, expr: &Expr) -> Result<WasmScalar, WasmError> {
        self.emit_expr_hint(expr, None)
    }

        pub fn emit_expr_hint(
        &mut self,
        expr: &Expr,
        hint: Option<WasmScalar>,
    ) -> Result<WasmScalar, WasmError> {
        match expr {
            Expr::IntLit(n, _) => match hint {
                Some(WasmScalar::Decimal) => {
                    emit_dec_from_i128(self, *n, 0);
                    Ok(WasmScalar::Decimal)
                }
                Some(WasmScalar::Int(w)) if w.bit_width() <= 32 => {
                    self.code.i32_const(*n as i32);
                    Ok(WasmScalar::Int(w))
                }
                Some(WasmScalar::Int(w)) => {
                    self.code.i64_const(*n as i64);
                    Ok(WasmScalar::Int(w))
                }
                _ => {
                    self.code.i64_const(*n as i64);
                    Ok(WasmScalar::Int(IntWidth::Int64))
                }
            },
            Expr::FloatLit(v, raw, _) => match hint {
                Some(WasmScalar::Decimal) => {
                    emit_dec_str_lit(self, raw, false);
                    Ok(WasmScalar::Decimal)
                }
                Some(WasmScalar::F32) => {
                    self.code.f32_const(*v as f32);
                    Ok(WasmScalar::F32)
                }
                _ => {
                    self.code.f64_const(*v);
                    Ok(WasmScalar::F64)
                }
            },
            Expr::BoolLit(b, _) => {
                self.code.i64_const(i64::from(*b));
                Ok(WasmScalar::Bool)
            }
            Expr::Var(name, _) => self.emit_var_expr(name),
            Expr::UnitWrap { expr, unit, .. } => {
                let Some(base) = self.env.units.get(unit) else {
                    return self.fail(format!("unknown unit `{unit}` in WASM"));
                };
                let Some(u_scalar) = self.env.scalar_kind(base) else {
                    return self.fail(format!(
                        "unit `{unit}` base type `{base}` is unsupported in WebAssembly 1.0"
                    ));
                };
                self.emit_expr_hint(expr, Some(u_scalar))
            }
            Expr::Cast { expr, ty, .. } => {
                let Some(dst) = self.env.scalar_kind(ty) else {
                    return self.fail(format!("unsupported WASM cast target type `{ty}`"));
                };
                let use_direct_hint = match dst {
                    WasmScalar::Int(width) => expr.integer_literal().is_some_and(|n| width.in_range(n)),
                    WasmScalar::F32 | WasmScalar::F64 => is_float_lit_expr(expr),
                    WasmScalar::Decimal => match expr.as_ref() {
                        Expr::IntLit(_, _) | Expr::FloatLit(_, _, _) => true,
                        Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => {
                            matches!(inner.as_ref(), Expr::IntLit(_, _) | Expr::FloatLit(_, _, _))
                        }
                        _ => false,
                    },
                    WasmScalar::Bool => false,
                };
                let src = if use_direct_hint {
                    self.emit_expr_hint(expr, Some(dst))?
                } else {
                    self.emit_expr(expr)?
                };
                emit_checked_wasm_cast(self, src, dst);
                Ok(dst)
            }
            Expr::Unary { op, expr, .. } => emit_unary_expr(self, *op, expr, hint),
            Expr::Binary { op, lhs, rhs, .. } => emit_binary_expr(self, *op, lhs, rhs, hint),
            Expr::FieldAccess { field, .. } => {
                let (ty, loc) = self.resolve_rvalue_or_place(expr)?;
                let WasmType::Scalar(scalar) = ty else {
                    return self.fail(format!("field `.{field}` is not a scalar value"));
                };
                let off = self.push_loc_base(&loc, 0)?;
                self.code.load_val(wasm_val_type(scalar), off);
                Ok(scalar)
            }
            Expr::Call { callee, args, .. } => match self.emit_intrinsic_call(callee, args, hint)? {
                Some(scalar) => Ok(scalar),
                None => self.emit_invoke(callee, args, None)?
                    .ok_or_else(|| WasmError::Lower {
                        function: self.fn_name.to_string(),
                        message: format!("call to `{callee}` does not yield a scalar value"),
                    }),
            },
            Expr::Old { expr: inner, .. } => {
                if let Some(binding) =
                    self.old_bindings.get(&crate::jit::contracts::old_expr_key(expr)).cloned()
                {
                    match binding {
                        super::lower::Binding::Scalar { idx, scalar } => {
                            self.code.local_get(idx);
                            Ok(scalar)
                        }
                        _ => self.fail("`old(...)` snapshot is an aggregate, not a scalar"),
                    }
                } else if self.in_old_capture {
                    self.emit_expr_hint(inner, hint)
                } else {
                    self.fail("`old(...)` is only valid inside `ensures` contracts")
                }
            }
            // @sace-calls emit_branch_value
            Expr::If { .. } | Expr::Match { .. } => self.emit_branch_value(expr, hint),
            _ => self.fail("unsupported expression in WebAssembly 1.0 backend"),
        }
    }
}
