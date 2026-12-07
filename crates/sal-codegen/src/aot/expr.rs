//! AOT scalar, decimal, cast, unary/binary, builtin, call, and field-read expression lowering.

use super::AotError;
use super::layout::AotTypeKind;
use super::lower::{AotBinding, ObjectFnLowerer};
use crate::jit::builtins::{BuiltinSpec, lookup_builtin};
use crate::jit::checked::{
    TrapSink, emit_checked_int_binop, emit_checked_int_neg, emit_float_binop_shared,
    is_float_lit_expr, is_pure_int_expr,
};
use crate::jit::checked_cast::emit_non_dec_cast;
use crate::jit::{
    ClifScalar, clif_type_of, narrow_i64_to_scalar, scalar_of_type_expr, widen_int_to_i64,
};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MemFlagsData, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{BinOp, CallArg, Expr, TypeExpr, UnaryOp};
use sal_core::checker::builtin_fn_sig;
use sal_core::numeric::IntWidth;

impl<'a, 'b, 'c> ObjectFnLowerer<'a, 'b, 'c> {
    pub fn emit_short_circuit(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<(Value, ClifScalar), AotError> {
        let (l, _) = self.emit_scalar(lhs)?;
        if self.builder.func.dfg.value_type(l) != types::I64 {
            return self.fail(format!("logical `{op}` left operand must be Bool/Int"));
        }
        let lb = self.builder.ins().icmp_imm_s(IntCC::NotEqual, l, 0);
        let rhs_blk = self.builder.create_block();
        let join_blk = self.builder.create_block();
        let out = self.builder.append_block_param(join_blk, types::I64);
        if matches!(op, BinOp::And) {
            let zero = self.builder.ins().iconst(types::I64, 0);
            self.builder
                .ins()
                .brif(lb, rhs_blk, &[], join_blk, &[BlockArg::Value(zero)]);
        } else {
            let one = self.builder.ins().iconst(types::I64, 1);
            self.builder
                .ins()
                .brif(lb, join_blk, &[BlockArg::Value(one)], rhs_blk, &[]);
        }
        self.builder.switch_to_block(rhs_blk);
        self.builder.seal_block(rhs_blk);
        let (r, _) = self.emit_scalar(rhs)?;
        if self.builder.func.dfg.value_type(r) != types::I64 {
            return self.fail(format!("logical `{op}` right operand must be Bool/Int"));
        }
        let rb = self.builder.ins().icmp_imm_s(IntCC::NotEqual, r, 0);
        let r_ext = self.builder.ins().uextend(types::I64, rb);
        self.builder.ins().jump(join_blk, &[BlockArg::Value(r_ext)]);
        self.builder.switch_to_block(join_blk);
        self.builder.seal_block(join_blk);
        Ok((out, ClifScalar::Bool))
    }

    pub fn emit_unary(
        &mut self,
        op: UnaryOp,
        expr: &Expr,
        hint: Option<ClifScalar>,
    ) -> Result<(Value, ClifScalar), AotError> {
        match op {
            UnaryOp::Neg => {
                if let Expr::IntLit(n, _) = expr {
                    let neg_val = n.checked_neg().ok_or_else(|| AotError::Lower {
                        function: self.fn_name.to_string(),
                        message: "negating integer literal overflows".to_string(),
                    })?;
                    if hint == Some(ClifScalar::Decimal) {
                        return self.emit_dec_int_lit(neg_val);
                    }
                    if hint.is_none() || matches!(hint, Some(ClifScalar::Int(_))) {
                        let w = match hint {
                            Some(ClifScalar::Int(w)) => w,
                            _ => IntWidth::Int64,
                        };
                        if !w.in_range(neg_val) {
                            return self.fail(format!(
                                "integer literal `{neg_val}` is out of range for `{w:?}`"
                            ));
                        }
                        let s = ClifScalar::Int(w);
                        return Ok((self.builder.ins().iconst(clif_type_of(s), neg_val as i64), s));
                    }
                }
                if let Expr::FloatLit(_, raw, _) = expr
                    && hint == Some(ClifScalar::Decimal)
                {
                    let neg_raw = format!("-{raw}");
                    return self.emit_dec_str_lit(&neg_raw);
                }
                let (val, scalar) = self.emit_scalar_hint(expr, hint)?;
                match scalar {
                    ClifScalar::Decimal => {
                        let h = self.call_rt_i64("sal_rt_dec_neg", &[val])?;
                        self.trap_if_arith_error()?;
                        Ok((h, ClifScalar::Decimal))
                    }
                    ClifScalar::F32 | ClifScalar::F64 => Ok((self.builder.ins().fneg(val), scalar)),
                    ClifScalar::Int(w) => {
                        let mut trap = TrapSink::Aot;
                        let neg = emit_checked_int_neg(self.builder, w, val, &mut trap)
                            .map_err(|message| AotError::Lower {
                                function: self.fn_name.to_string(),
                                message,
                            })?;
                        Ok((neg, scalar))
                    }
                    _ => self.fail("unsupported unary negation operand in AOT"),
                }
            }
            UnaryOp::Not => {
                let (val, _) = self.emit_scalar(expr)?;
                let cmp = self.builder.ins().icmp_imm_s(IntCC::Equal, val, 0);
                Ok((self.builder.ins().uextend(types::I64, cmp), ClifScalar::Bool))
            }
        }
    }

    pub fn emit_cast(&mut self, expr: &Expr, ty: &TypeExpr) -> Result<(Value, ClifScalar), AotError> {
        let dst = scalar_of_type_expr(ty, self.ctx.units);
        let use_direct_hint = match dst {
            ClifScalar::Int(width) => expr.integer_literal().is_some_and(|n| width.in_range(n)),
            ClifScalar::F32 | ClifScalar::F64 => is_float_lit_expr(expr),
            ClifScalar::Decimal => is_pure_int_expr(expr) || is_float_lit_expr(expr),
            _ => false,
        };
        let (val, src) = if use_direct_hint {
            self.emit_scalar_hint(expr, Some(dst))?
        } else {
            self.emit_scalar(expr)?
        };
        if src == dst {
            return Ok((val, dst));
        }
        if src == ClifScalar::Decimal || dst == ClifScalar::Decimal {
            let out = self.emit_dec_cast(val, src, dst)?;
            return Ok((out, dst));
        }
        let mut trap = TrapSink::Aot;
        let out = emit_non_dec_cast(self.builder, val, src, dst, &mut trap).map_err(|message| {
            AotError::Lower {
                function: self.fn_name.to_string(),
                message,
            }
        })?;
        Ok((out, dst))
    }

    pub fn emit_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<ClifScalar>,
    ) -> Result<(Value, ClifScalar), AotError> {
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.emit_short_circuit(op, lhs, rhs);
        }
        let op_hint = if matches!(
            op,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
        ) {
            hint
        } else {
            None
        };
        let (l, lt, r, rt) = if op_hint.is_none()
            && lhs.is_untyped_numeric()
            && !rhs.is_untyped_numeric()
        {
            let (r, rt) = self.emit_scalar(rhs)?;
            let (l, lt) = self.emit_scalar_hint(lhs, Some(rt))?;
            (l, lt, r, rt)
        } else {
            let (l, lt) = self.emit_scalar_hint(lhs, op_hint)?;
            let (r, rt) = self.emit_scalar_hint(rhs, Some(lt))?;
            (l, lt, r, rt)
        };
        if clif_type_of(lt) != clif_type_of(rt) {
            return self.fail(format!("binary `{op}` operand type mismatch: {lt:?} vs {rt:?}"));
        }
        let fn_name = self.fn_name;
        let map_err = |message: String| AotError::Lower {
            function: fn_name.to_string(),
            message,
        };
        let mut trap = TrapSink::Aot;
        match lt {
            ClifScalar::Decimal => self.emit_dec_binop(op, l, r),
            ClifScalar::F32 | ClifScalar::F64 => {
                emit_float_binop_shared(self.builder, op, lt, l, r).map_err(map_err)
            }
            ClifScalar::Int(w) => {
                emit_checked_int_binop(self.builder, op, w, l, r, &mut trap).map_err(map_err)
            }
            _ => emit_checked_int_binop(self.builder, op, IntWidth::Int64, l, r, &mut trap)
                .map_err(map_err),
        }
    }

    pub fn emit_builtin_call(
        &mut self,
        callee: &str,
        spec: BuiltinSpec,
        args: &[CallArg],
    ) -> Result<(Value, ClifScalar), AotError> {
        if args.len() != spec.arity {
            return self.fail(format!(
                "builtin `{callee}` expects {} arg(s), got {}",
                spec.arity,
                args.len()
            ));
        }
        let bsig = builtin_fn_sig(callee);
        let mut i64_args = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            let hint = bsig
                .as_ref()
                .and_then(|s| s.params.get(idx))
                .map(|p| scalar_of_type_expr(&p.ty, self.ctx.units));
            let (val, scalar) = self.emit_scalar_hint(&arg.expr, hint)?;
            let widened = widen_int_to_i64(self.builder, val, scalar);
            let ty = self.builder.func.dfg.value_type(widened);
            if ty != types::I64 {
                return self.fail(format!("builtin `{callee}` arg {idx} expects Int/handle, got {ty}"));
            }
            i64_args.push(widened);
        }
        let raw = self.call_rt_i64(spec.symbol, &i64_args)?;
        if callee.starts_with("decimal") {
            self.trap_if_arith_error()?;
        }
        let ret_scalar = bsig.map_or(ClifScalar::Int(IntWidth::Int64), |s| {
            scalar_of_type_expr(&s.ret, self.ctx.units)
        });
        Ok((narrow_i64_to_scalar(self.builder, raw, ret_scalar), ret_scalar))
    }

        pub fn emit_call(
        &mut self,
        callee: &str,
        args: &[CallArg],
        sret: Option<Value>,
    ) -> Result<(Value, ClifScalar), AotError> {
        let meta = match self.ctx.funcs.get(callee) {
            Some(meta) => meta,
            None => match lookup_builtin(callee) {
                Some(spec) => return self.emit_builtin_call(callee, spec, args),
                None => return self.fail(format!("unknown call target `{callee}`")),
            },
        };
        if args.len() != meta.sig.params.len() {
            return self.fail(format!(
                "`{callee}` expects {} arg(s), got {}",
                meta.sig.params.len(),
                args.len()
            ));
        }
        let (lowered, writebacks) = self.lower_call_args(args, &meta.sig.params, sret)?;
        let func_ref = self.obj_mod.declare_func_in_func(meta.id, self.builder.func);
        let inst = self.builder.ins().call(func_ref, &lowered);
        self.emit_edit_scalar_writebacks(&writebacks);
        let result = self
            .builder
            .inst_results(inst)
            .first()
            .copied()
            .unwrap_or_else(|| self.builder.ins().iconst(types::I64, 0));
        if callee.starts_with("sal_rt_dec_") {
            self.trap_if_arith_error()?;
        }
        Ok((result, meta.ret_scalar))
    }

    pub fn emit_scalar(&mut self, expr: &Expr) -> Result<(Value, ClifScalar), AotError> {
        self.emit_scalar_hint(expr, None)
    }

    pub fn emit_scalar_hint(
        &mut self,
        expr: &Expr,
        hint: Option<ClifScalar>,
    ) -> Result<(Value, ClifScalar), AotError> {
        match expr {
            Expr::IntLit(n, _) => match hint {
                Some(ClifScalar::Decimal) => self.emit_dec_int_lit(*n),
                Some(ClifScalar::Int(w)) => {
                    let s = ClifScalar::Int(w);
                    Ok((self.builder.ins().iconst(clif_type_of(s), *n as i64), s))
                }
                _ => Ok((
                    self.builder.ins().iconst(types::I64, *n as i64),
                    ClifScalar::Int(IntWidth::Int64),
                )),
            },
            Expr::FloatLit(f, raw, _) => match hint {
                Some(ClifScalar::Decimal) => self.emit_dec_str_lit(raw),
                Some(ClifScalar::F32) => Ok((self.builder.ins().f32const(*f as f32), ClifScalar::F32)),
                _ => Ok((self.builder.ins().f64const(*f), ClifScalar::F64)),
            },
            Expr::BoolLit(b, _) => {
                Ok((self.builder.ins().iconst(types::I64, i64::from(*b)), ClifScalar::Bool))
            }
            Expr::StrLit(s, _) => Ok((
                self.emit_bytes_lit_call("sal_rt_str_from_utf8", s)?,
                ClifScalar::Handle,
            )),
            Expr::Var(name, _) => match self.bindings.get(name) {
                Some(AotBinding::Scalar { var, scalar }) => {
                    Ok((self.builder.use_var(*var), *scalar))
                }
                Some(AotBinding::EditScalar { ptr_var, scalar }) => {
                    let ptr = self.builder.use_var(*ptr_var);
                    let val = self.builder.ins().load(
                        clif_type_of(*scalar),
                        MemFlagsData::trusted(),
                        ptr,
                        0,
                    );
                    Ok((val, *scalar))
                }
                None if name == "Unit" => Ok((self.builder.ins().iconst(types::I64, 0), ClifScalar::Handle)),
                _ => self.fail(format!("cannot read `{name}` as scalar")),
            },
            Expr::UnitWrap { expr, unit, .. } => {
                let u_hint = self
                    .ctx
                    .units
                    .get(unit)
                    .map(|b| scalar_of_type_expr(b, self.ctx.units))
                    .or(hint);
                self.emit_scalar_hint(expr, u_hint)
            }
            Expr::Cast { expr, ty, .. } => self.emit_cast(expr, ty),
            Expr::Unary { op, expr, .. } => self.emit_unary(*op, expr, hint),
            Expr::Binary { op, lhs, rhs, .. } => self.emit_binary(*op, lhs, rhs, hint),
            Expr::FieldAccess { base, field, .. } => {
                let Some((rec_name, ptr, base_off)) = self.resolve_record_addr(base)? else {
                    return self.fail(format!("unsupported field access `.{field}` in AOT lowering"));
                };
                let Some(fmeta) = self.ctx.records.get(&rec_name).and_then(|m| m.field(field)) else {
                    return self.fail(format!("unknown field `{field}` on `{rec_name}`"));
                };
                let AotTypeKind::Scalar(fscalar) = fmeta.kind else {
                    return self.fail(format!("cannot read aggregate field `{rec_name}.{field}` as scalar"));
                };
                let Some(total_off) = base_off.checked_add(fmeta.offset) else {
                    return self.fail("field read offset overflow");
                };
                let loaded = self.builder.ins().load(
                    clif_type_of(fscalar),
                    MemFlagsData::trusted(),
                    ptr,
                    total_off,
                );
                Ok((loaded, fscalar))
            }
            Expr::Call { callee, args, .. } => self.emit_call(callee, args, None),
            _ => self.fail("unsupported expression in AOT lowering"),
        }
    }
}
