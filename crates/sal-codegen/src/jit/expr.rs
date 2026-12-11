use super::checked::{
    TrapSink, emit_checked_int_binop, emit_checked_int_neg, emit_float_binop_shared,
    is_float_lit_expr, is_pure_int_expr,
};
use super::lower::{FnLowerer, LocalSlot};
use super::numeric::{lower_decimal_binop, lower_numeric_cast};
use super::{ClifScalar, JitError, JitType, clif_type_of, scalar_of_type_expr};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_module::Module as ClifModule;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MemFlagsData, Value, types};
use sal_core::ast::{BinOp, Expr, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;

pub fn lower_dec_int_lit<M: ClifModule>(
    lowerer: &mut FnLowerer<'_, '_, '_, M>,
    val: i128,
) -> Result<(Value, ClifScalar), JitError> {
    let h = if let Ok(v64) = i64::try_from(val) {
        let arg = lowerer.builder.ins().iconst(types::I64, v64);
        lowerer.builtins.call_rt_i64(
            lowerer.fn_name,
            "sal_rt_dec_from_int",
            &[arg],
            lowerer.builder,
            lowerer.jit_module,
        )?
    } else {
        let raw = val.to_string();
        lowerer.builtins.lower_dec_lit(
            lowerer.fn_name,
            &raw,
            lowerer.env.ptr_ty,
            lowerer.builder,
            lowerer.jit_module,
        )?
    };
    lowerer.bail_if_arith_error()?;
    Ok((h, ClifScalar::Decimal))
}

fn lower_unary_expr<M: ClifModule>(
    lowerer: &mut FnLowerer<'_, '_, '_, M>,
    op: UnaryOp,
    expr: &Expr,
    hint: Option<ClifScalar>,
) -> Result<(Value, ClifScalar), JitError> {
    match op {
        UnaryOp::BitNot => lowerer.lower_bit_not(expr, hint),
        UnaryOp::Neg => {
            if let Expr::IntLit(n, _) = expr {
                let neg_val = n
                    .checked_neg()
                    .ok_or_else(|| JitError::Lower {
                        function: lowerer.fn_name.to_string(),
                        message: "negating integer literal overflows".to_string(),
                    })?;
                if hint == Some(ClifScalar::Decimal) {
                    return lower_dec_int_lit(lowerer, neg_val);
                }
                if hint.is_none() || matches!(hint, Some(ClifScalar::Int(_))) {
                    let w = match hint {
                        Some(ClifScalar::Int(w)) => w,
                        _ => IntWidth::Int64,
                    };
                    if !w.in_range(neg_val) {
                        return lowerer.err(format!(
                            "integer literal `{neg_val}` is out of range for `{w:?}`"
                        ));
                    }
                    let s = ClifScalar::Int(w);
                    return Ok((lowerer.builder.ins().iconst(clif_type_of(s), neg_val as i64), s));
                }
            }
            if let Expr::FloatLit(_, raw, _) = expr
                && hint == Some(ClifScalar::Decimal)
            {
                let neg_raw = format!("-{raw}");
                let h = lowerer.builtins.lower_dec_lit(
                    lowerer.fn_name,
                    &neg_raw,
                    lowerer.env.ptr_ty,
                    lowerer.builder,
                    lowerer.jit_module,
                )?;
                lowerer.bail_if_arith_error()?;
                return Ok((h, ClifScalar::Decimal));
            }
            let (v, scalar) = lowerer.lower_scalar_expr_hint(expr, hint)?;
            match scalar {
                ClifScalar::Decimal => {
                    let h = lowerer.builtins.call_rt_i64(
                        lowerer.fn_name,
                        "sal_rt_dec_neg",
                        &[v],
                        lowerer.builder,
                        lowerer.jit_module,
                    )?;
                    lowerer.bail_if_arith_error()?;
                    Ok((h, ClifScalar::Decimal))
                }
                ClifScalar::F32 | ClifScalar::F64 => Ok((lowerer.builder.ins().fneg(v), scalar)),
                ClifScalar::Int(w) => {
                    let ret_clif_ty = lowerer.ret_clif_ty();
                    let fn_name = lowerer.fn_name;
                    let mut trap = TrapSink {
                        mode: lowerer.env.mode,
                        fn_name,
                        ret_clif_ty,
                        module: lowerer.jit_module,
                        builtins: lowerer.builtins,
                    };
                    let res = emit_checked_int_neg(lowerer.builder, w, v, &mut trap)
                        .map_err(|message| JitError::Lower {
                            function: fn_name.to_string(),
                            message,
                        })?;
                    Ok((res, scalar))
                }
                _ => lowerer.err("unsupported unary negation operand in JIT"),
            }
        }
        UnaryOp::Not => {
            let (v, _) = lowerer.lower_scalar_expr(expr)?;
            let cmp = lowerer.builder.ins().icmp_imm_s(IntCC::Equal, v, 0);
            Ok((lowerer.builder.ins().uextend(types::I64, cmp), ClifScalar::Bool))
        }
    }
}

impl<'a, 'b, 'c, M: ClifModule> FnLowerer<'a, 'b, 'c, M> {
    // @sace-calls emit_scalar_binop
    fn lower_binary_op(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<ClifScalar>,
    ) -> Result<(Value, ClifScalar), JitError> {
        if matches!(op, BinOp::And | BinOp::Or) {
            let (l, _) = self.lower_scalar_expr(lhs)?;
            if self.builder.func.dfg.value_type(l) != types::I64 {
                return self.err(format!("logical `{op}` left operand must be Bool/Int"));
            }
            let lb = self.builder.ins().icmp_imm_s(IntCC::NotEqual, l, 0);
            let rhs_block = self.builder.create_block();
            let merge_block = self.builder.create_block();
            let result = self.builder.append_block_param(merge_block, types::I64);
            if matches!(op, BinOp::And) {
                let zero = self.builder.ins().iconst(types::I64, 0);
                self.builder
                    .ins()
                    .brif(lb, rhs_block, &[], merge_block, &[BlockArg::Value(zero)]);
            } else {
                let one = self.builder.ins().iconst(types::I64, 1);
                self.builder
                    .ins()
                    .brif(lb, merge_block, &[BlockArg::Value(one)], rhs_block, &[]);
            }
            self.builder.switch_to_block(rhs_block);
            self.builder.seal_block(rhs_block);
            let (r, _) = self.lower_scalar_expr(rhs)?;
            if self.builder.func.dfg.value_type(r) != types::I64 {
                return self.err(format!("logical `{op}` right operand must be Bool/Int"));
            }
            let rb = self.builder.ins().icmp_imm_s(IntCC::NotEqual, r, 0);
            let r_ext = self.builder.ins().uextend(types::I64, rb);
            self.builder.ins().jump(merge_block, &[BlockArg::Value(r_ext)]);
            self.builder.switch_to_block(merge_block);
            self.builder.seal_block(merge_block);
            return Ok((result, ClifScalar::Bool));
        }
        if op.is_bitwise() {
            return self.lower_bitwise_op(op, lhs, rhs, hint);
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
            let (r, rt) = self.lower_scalar_expr(rhs)?;
            let (l, lt) = self.lower_scalar_expr_hint(lhs, Some(rt))?;
            (l, lt, r, rt)
        } else {
            let (l, lt) = self.lower_scalar_expr_hint(lhs, op_hint)?;
            let (r, rt) = self.lower_scalar_expr_hint(rhs, Some(lt))?;
            (l, lt, r, rt)
        };
        if clif_type_of(lt) != clif_type_of(rt) {
            return self.err(format!("binary `{op}` operand type mismatch: {lt:?} vs {rt:?}"));
        }
        self.emit_scalar_binop(op, l, r, lt)
    }

    /// Arithmetic or comparison `op` on two already-lowered operands of type `lt`.
    pub fn emit_scalar_binop(&mut self, op: BinOp, l: Value, r: Value, lt: ClifScalar) -> Result<(Value, ClifScalar), JitError> {
        let fn_name = self.fn_name;
        let ret_clif_ty = self.ret_clif_ty();
        let map_err = |message: String| JitError::Lower {
            function: fn_name.to_string(),
            message,
        };
        match lt {
            ClifScalar::Decimal => lower_decimal_binop(
                self.env.mode,
                fn_name,
                ret_clif_ty,
                op,
                l,
                r,
                self.builder,
                self.jit_module,
                self.builtins,
            ),
            ClifScalar::F32 | ClifScalar::F64 => {
                emit_float_binop_shared(self.builder, op, lt, l, r).map_err(map_err)
            }
            ClifScalar::Int(w) => {
                let mut trap = TrapSink {
                    mode: self.env.mode,
                    fn_name,
                    ret_clif_ty,
                    module: self.jit_module,
                    builtins: self.builtins,
                };
                emit_checked_int_binop(self.builder, op, w, l, r, &mut trap).map_err(map_err)
            }
            ClifScalar::Bool | ClifScalar::Bytes | ClifScalar::Handle => {
                let mut trap = TrapSink {
                    mode: self.env.mode,
                    fn_name,
                    ret_clif_ty,
                    module: self.jit_module,
                    builtins: self.builtins,
                };
                emit_checked_int_binop(self.builder, op, IntWidth::Int64, l, r, &mut trap)
                    .map_err(map_err)
            }
        }
    }

    fn lower_cast(&mut self, expr: &Expr, target: &TypeExpr) -> Result<(Value, ClifScalar), JitError> {
        let dst = scalar_of_type_expr(target, self.env.units);
        let use_direct_hint = match dst {
            ClifScalar::Int(width) => expr.integer_literal().is_some_and(|n| width.in_range(n)),
            ClifScalar::F32 | ClifScalar::F64 => is_float_lit_expr(expr),
            ClifScalar::Decimal => is_pure_int_expr(expr) || is_float_lit_expr(expr),
            _ => false,
        };
        let (val, src) = if use_direct_hint {
            self.lower_scalar_expr_hint(expr, Some(dst))?
        } else {
            self.lower_scalar_expr(expr)?
        };
        lower_numeric_cast(
            self.env.mode,
            self.fn_name,
            self.ret_clif_ty(),
            val,
            src,
            dst,
            self.builder,
            self.jit_module,
            self.builtins,
        )
    }

    pub fn lower_scalar_expr(&mut self, expr: &Expr) -> Result<(Value, ClifScalar), JitError> {
        self.lower_scalar_expr_hint(expr, None)
    }

    pub fn lower_scalar_expr_hint(
        &mut self,
        expr: &Expr,
        hint: Option<ClifScalar>,
    ) -> Result<(Value, ClifScalar), JitError> {
        match expr {
            Expr::IntLit(n, _) => match hint {
                Some(ClifScalar::Decimal) => lower_dec_int_lit(self, *n),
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
                Some(ClifScalar::Decimal) => {
                    let h = self.builtins.lower_dec_lit(
                        self.fn_name,
                        raw,
                        self.env.ptr_ty,
                        self.builder,
                        self.jit_module,
                    )?;
                    self.bail_if_arith_error()?;
                    Ok((h, ClifScalar::Decimal))
                }
                Some(ClifScalar::F32) => {
                    Ok((self.builder.ins().f32const(*f as f32), ClifScalar::F32))
                }
                _ => Ok((self.builder.ins().f64const(*f), ClifScalar::F64)),
            },
            Expr::BoolLit(b, _) => Ok((
                self.builder.ins().iconst(types::I64, i64::from(*b)),
                ClifScalar::Bool,
            )),
            Expr::StrLit(s, _) => Ok((
                self.builtins.lower_str_lit(
                    self.fn_name,
                    s,
                    self.env.ptr_ty,
                    self.builder,
                    self.jit_module,
                )?,
                ClifScalar::Handle,
            )),
            Expr::Var(name, _) => match self.locals.get(name) {
                Some(LocalSlot::Scalar { var, ty }) => Ok((self.builder.use_var(*var), *ty)),
                Some(LocalSlot::EditScalar { ptr_var, ty }) => {
                    let (ptr_var, ty) = (*ptr_var, *ty);
                    let ptr = self.builder.use_var(ptr_var);
                    let val = self.builder.ins().load(clif_type_of(ty), MemFlagsData::trusted(), ptr, 0);
                    Ok((val, ty))
                }
                None if name == "Unit" => Ok((self.builder.ins().iconst(types::I64, 0), ClifScalar::Handle)),
                _ => self.err(format!("cannot load `{name}` as scalar")),
            },
            Expr::UnitWrap { expr, unit, .. } => {
                let unit_hint = self
                    .env
                    .units
                    .get(unit)
                    .map(|b| scalar_of_type_expr(b, self.env.units))
                    .or(hint);
                self.lower_scalar_expr_hint(expr, unit_hint)
            }
            Expr::Cast { expr, ty, .. } => self.lower_cast(expr, ty),
            Expr::Unary { op, expr, .. } => lower_unary_expr(self, *op, expr, hint),
            Expr::Binary { op, lhs, rhs, .. } => self.lower_binary_op(*op, lhs, rhs, hint),
            Expr::FieldAccess { base, field, .. } => match self.resolve_field_place(base, field, true)? {
                Some((ptr, off, JitType::Scalar(scalar))) => Ok((
                    self.builder.ins().load(
                        clif_type_of(scalar),
                        MemFlagsData::trusted(),
                        ptr,
                        off,
                    ),
                    scalar,
                )),
                Some(_) => self.err(format!("field `.{field}` is an aggregate, not a scalar")),
                None => self.err(format!("unsupported field access `.{field}`")),
            },
            // @sace-calls lower_intrinsic_call
            Expr::Call { callee, args, .. } => match self.lower_intrinsic_call(callee, args, hint)? {
                Some(lowered) => Ok(lowered),
                None => self.lower_fn_call(callee, args, None),
            },
            Expr::Old { expr: inner, .. } => {
                if let Some(slot) = self.old_slots.get(&super::contracts::old_expr_key(expr)).cloned() {
                    match slot {
                        LocalSlot::Scalar { var, ty } => Ok((self.builder.use_var(var), ty)),
                        _ => self.err("`old(...)` snapshot is an aggregate, not a scalar"),
                    }
                } else if self.in_old_capture {
                    self.lower_scalar_expr_hint(inner, hint)
                } else {
                    self.err("`old(...)` is only valid inside `ensures` contracts")
                }
            }
            Expr::If { .. } | Expr::Match { .. } => self.lower_branch_value(expr, hint),
            _ => self.err("unsupported expression in JIT scalar lowering"),
        }
    }
}
