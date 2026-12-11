//! Shared checked integer arithmetic, float arithmetic, and checked cast lowering
//! for Cranelift JIT (in-process sticky error trap) and AOT (hardware trap).

use super::builtins::BuiltinCache;
use super::numeric::{ClifScalar, clif_type_of};
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{InstBuilder, TrapCode, Type, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{Linkage, Module as ClifModule};
use sal_core::ast::{BinOp, Expr, UnaryOp};
use sal_core::numeric::IntWidth;

/// Target trap and literal-linkage policy shared across Cranelift JIT and AOT lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ClifTargetMode {
    Jit,
    Aot,
}

impl ClifTargetMode {
    #[must_use]
    pub const fn data_linkage(self) -> Linkage {
        match self {
            Self::Jit => Linkage::Preemptible,
            Self::Aot => Linkage::Local,
        }
    }
}

/// Backend-specific trap handler shared across Cranelift JIT and AOT lowering.
pub(crate) struct TrapSink<'a, 'b, M: ClifModule> {
    pub mode: ClifTargetMode,
    pub fn_name: &'a str,
    pub ret_clif_ty: Type,
    pub module: &'b mut M,
    pub builtins: &'b mut BuiltinCache,
}

pub fn zero_for_clif_type(builder: &mut FunctionBuilder<'_>, ty: Type) -> Value {
    if ty == types::F32 {
        builder.ins().f32const(0.0)
    } else if ty == types::F64 {
        builder.ins().f64const(0.0)
    } else {
        builder.ins().iconst(ty, 0)
    }
}

impl<'a, 'b, M: ClifModule> TrapSink<'a, 'b, M> {
    pub fn emit_trap_if(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        cond: Value,
        code: TrapCode,
    ) -> Result<(), String> {
        let trap_blk = builder.create_block();
        let ok_blk = builder.create_block();
        builder.ins().brif(cond, trap_blk, &[], ok_blk, &[]);
        builder.switch_to_block(trap_blk);
        builder.seal_block(trap_blk);
        match self.mode {
            ClifTargetMode::Aot => {
                builder.ins().trap(code);
            }
            ClifTargetMode::Jit => {
                let _ = self
                    .builtins
                    .call_rt_i64(self.fn_name, "sal_rt_set_arith_error", &[], builder, self.module)
                    .map_err(|e| e.to_string())?;
                let zero = zero_for_clif_type(builder, self.ret_clif_ty);
                builder.ins().return_(&[zero]);
            }
        }
        builder.switch_to_block(ok_blk);
        builder.seal_block(ok_blk);
        Ok(())
    }

    pub fn emit_bail_if_arith_error(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
    ) -> Result<(), String> {
        let had = self
            .builtins
            .call_rt_i64(self.fn_name, "sal_rt_has_arith_error", &[], builder, self.module)
            .map_err(|e| e.to_string())?;
        let cond = builder.ins().icmp_imm_s(IntCC::NotEqual, had, 0);
        let trap_blk = builder.create_block();
        let ok_blk = builder.create_block();
        builder.ins().brif(cond, trap_blk, &[], ok_blk, &[]);
        builder.switch_to_block(trap_blk);
        builder.seal_block(trap_blk);
        match self.mode {
            ClifTargetMode::Aot => {
                builder.ins().trap(TrapCode::INTEGER_OVERFLOW);
            }
            ClifTargetMode::Jit => {
                let zero = zero_for_clif_type(builder, self.ret_clif_ty);
                builder.ins().return_(&[zero]);
            }
        }
        builder.switch_to_block(ok_blk);
        builder.seal_block(ok_blk);
        Ok(())
    }
}

/// True iff `expr` consists solely of untyped integer literals and integer arithmetic (no floats).
pub fn is_pure_int_expr(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(_, _) => true,
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
            ..
        } => is_pure_int_expr(expr),
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem,
            lhs,
            rhs,
            ..
        } => is_pure_int_expr(lhs) && is_pure_int_expr(rhs),
        _ => false,
    }
}

/// True iff `expr` is a direct float literal or negated float literal.
pub fn is_float_lit_expr(expr: &Expr) -> bool {
    match expr {
        Expr::FloatLit(_, _, _) => true,
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
            ..
        } => matches!(expr.as_ref(), Expr::FloatLit(_, _, _)),
        _ => false,
    }
}

pub fn emit_sub64_arith<M: ClifModule>(
    builder: &mut FunctionBuilder<'_>,
    op: BinOp,
    width: IntWidth,
    l: Value,
    r: Value,
    trap: &mut TrapSink<'_, '_, M>,
) -> Result<Value, String> {
    let signed = width.is_signed();
    let clif_ty = clif_type_of(ClifScalar::Int(width));
    let l64 = if signed {
        builder.ins().sextend(types::I64, l)
    } else {
        builder.ins().uextend(types::I64, l)
    };
    let r64 = if signed {
        builder.ins().sextend(types::I64, r)
    } else {
        builder.ins().uextend(types::I64, r)
    };
    let res64 = if signed {
        let out = match op {
            BinOp::Add => builder.ins().iadd(l64, r64),
            BinOp::Sub => builder.ins().isub(l64, r64),
            _ => builder.ins().imul(l64, r64),
        };
        let lo = builder.ins().iconst(types::I64, width.min_val() as i64);
        let hi = builder.ins().iconst(types::I64, width.max_val() as i64);
        let too_lo = builder.ins().icmp(IntCC::SignedLessThan, out, lo);
        let too_hi = builder.ins().icmp(IntCC::SignedGreaterThan, out, hi);
        let ov = builder.ins().bor(too_lo, too_hi);
        trap.emit_trap_if(builder, ov, TrapCode::INTEGER_OVERFLOW)?;
        out
    } else if matches!(op, BinOp::Sub) {
        let under = builder.ins().icmp(IntCC::UnsignedLessThan, l64, r64);
        trap.emit_trap_if(builder, under, TrapCode::INTEGER_OVERFLOW)?;
        builder.ins().isub(l64, r64)
    } else {
        let out = match op {
            BinOp::Add => builder.ins().iadd(l64, r64),
            _ => builder.ins().imul(l64, r64),
        };
        let hi = builder.ins().iconst(types::I64, width.max_val() as i64);
        let ov = builder.ins().icmp(IntCC::UnsignedGreaterThan, out, hi);
        trap.emit_trap_if(builder, ov, TrapCode::INTEGER_OVERFLOW)?;
        out
    };
    Ok(builder.ins().ireduce(clif_ty, res64))
}

pub fn emit_i64_arith<M: ClifModule>(
    builder: &mut FunctionBuilder<'_>,
    op: BinOp,
    signed: bool,
    l: Value,
    r: Value,
    trap: &mut TrapSink<'_, '_, M>,
) -> Result<Value, String> {
    if signed {
        match op {
            BinOp::Add => {
                let sum = builder.ins().iadd(l, r);
                let x1 = builder.ins().bxor(sum, l);
                let x2 = builder.ins().bxor(sum, r);
                let both = builder.ins().band(x1, x2);
                let ov = builder.ins().icmp_imm_s(IntCC::SignedLessThan, both, 0);
                trap.emit_trap_if(builder, ov, TrapCode::INTEGER_OVERFLOW)?;
                Ok(sum)
            }
            BinOp::Sub => {
                let diff = builder.ins().isub(l, r);
                let x1 = builder.ins().bxor(l, r);
                let x2 = builder.ins().bxor(l, diff);
                let both = builder.ins().band(x1, x2);
                let ov = builder.ins().icmp_imm_s(IntCC::SignedLessThan, both, 0);
                trap.emit_trap_if(builder, ov, TrapCode::INTEGER_OVERFLOW)?;
                Ok(diff)
            }
            _ => {
                let lo = builder.ins().imul(l, r);
                let hi = builder.ins().smulhi(l, r);
                let sign_ext = builder.ins().sshr_imm_s(lo, 63);
                let ov = builder.ins().icmp(IntCC::NotEqual, hi, sign_ext);
                trap.emit_trap_if(builder, ov, TrapCode::INTEGER_OVERFLOW)?;
                Ok(lo)
            }
        }
    } else {
        match op {
            BinOp::Add => {
                let sum = builder.ins().iadd(l, r);
                let ov = builder.ins().icmp(IntCC::UnsignedLessThan, sum, l);
                trap.emit_trap_if(builder, ov, TrapCode::INTEGER_OVERFLOW)?;
                Ok(sum)
            }
            BinOp::Sub => {
                let ov = builder.ins().icmp(IntCC::UnsignedLessThan, l, r);
                trap.emit_trap_if(builder, ov, TrapCode::INTEGER_OVERFLOW)?;
                Ok(builder.ins().isub(l, r))
            }
            _ => {
                let lo = builder.ins().imul(l, r);
                let hi = builder.ins().umulhi(l, r);
                let ov = builder.ins().icmp_imm_s(IntCC::NotEqual, hi, 0);
                trap.emit_trap_if(builder, ov, TrapCode::INTEGER_OVERFLOW)?;
                Ok(lo)
            }
        }
    }
}

pub fn emit_checked_div_rem<M: ClifModule>(
    builder: &mut FunctionBuilder<'_>,
    op: BinOp,
    width: IntWidth,
    l: Value,
    r: Value,
    trap: &mut TrapSink<'_, '_, M>,
) -> Result<Value, String> {
    let signed = width.is_signed();
    let clif_ty = clif_type_of(ClifScalar::Int(width));
    let zero = builder.ins().iconst(clif_ty, 0);
    let is_zero = builder.ins().icmp(IntCC::Equal, r, zero);
    trap.emit_trap_if(builder, is_zero, TrapCode::INTEGER_DIVISION_BY_ZERO)?;
    if signed {
        let min_v = builder.ins().iconst(clif_ty, width.min_val() as i64);
        let neg_one = builder.ins().iconst(clif_ty, -1);
        let is_min = builder.ins().icmp(IntCC::Equal, l, min_v);
        let is_m1 = builder.ins().icmp(IntCC::Equal, r, neg_one);
        let ov = builder.ins().band(is_min, is_m1);
        trap.emit_trap_if(builder, ov, TrapCode::INTEGER_OVERFLOW)?;
    }
    let (wl, wr, needs_reduce) = if width.bit_width() < 32 {
        let el = if signed {
            builder.ins().sextend(types::I32, l)
        } else {
            builder.ins().uextend(types::I32, l)
        };
        let er = if signed {
            builder.ins().sextend(types::I32, r)
        } else {
            builder.ins().uextend(types::I32, r)
        };
        (el, er, true)
    } else {
        (l, r, false)
    };
    let raw = match (op, signed) {
        (BinOp::Div, true) => builder.ins().sdiv(wl, wr),
        (BinOp::Div, false) => builder.ins().udiv(wl, wr),
        (BinOp::Rem, true) => builder.ins().srem(wl, wr),
        _ => builder.ins().urem(wl, wr),
    };
    Ok(if needs_reduce {
        builder.ins().ireduce(clif_ty, raw)
    } else {
        raw
    })
}

pub fn emit_checked_int_binop<M: ClifModule>(
    builder: &mut FunctionBuilder<'_>,
    op: BinOp,
    width: IntWidth,
    l: Value,
    r: Value,
    trap: &mut TrapSink<'_, '_, M>,
) -> Result<(Value, ClifScalar), String> {
    let signed = width.is_signed();
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            let val = if width.bit_width() < 64 {
                emit_sub64_arith(builder, op, width, l, r, trap)?
            } else {
                emit_i64_arith(builder, op, signed, l, r, trap)?
            };
            Ok((val, ClifScalar::Int(width)))
        }
        BinOp::Div | BinOp::Rem => {
            let val = emit_checked_div_rem(builder, op, width, l, r, trap)?;
            Ok((val, ClifScalar::Int(width)))
        }
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let cc = match (op, signed) {
                (BinOp::Eq, _) => IntCC::Equal,
                (BinOp::Ne, _) => IntCC::NotEqual,
                (BinOp::Lt, true) => IntCC::SignedLessThan,
                (BinOp::Lt, false) => IntCC::UnsignedLessThan,
                (BinOp::Le, true) => IntCC::SignedLessThanOrEqual,
                (BinOp::Le, false) => IntCC::UnsignedLessThanOrEqual,
                (BinOp::Gt, true) => IntCC::SignedGreaterThan,
                (BinOp::Gt, false) => IntCC::UnsignedGreaterThan,
                (_, true) => IntCC::SignedGreaterThanOrEqual,
                (_, false) => IntCC::UnsignedGreaterThanOrEqual,
            };
            let cmp = builder.ins().icmp(cc, l, r);
            Ok((builder.ins().uextend(types::I64, cmp), ClifScalar::Bool))
        }
        BinOp::And | BinOp::Or => Err("logical op handled via short-circuit".to_string()),
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => Err(format!("bitwise `{op}` is not lowered by the JIT yet")),
    }
}

pub fn emit_checked_int_neg<M: ClifModule>(
    builder: &mut FunctionBuilder<'_>,
    width: IntWidth,
    val: Value,
    trap: &mut TrapSink<'_, '_, M>,
) -> Result<Value, String> {
    if !width.is_signed() {
        return Err(format!("cannot negate unsigned integer width `{width:?}`"));
    }
    let clif_ty = clif_type_of(ClifScalar::Int(width));
    let min_v = builder.ins().iconst(clif_ty, width.min_val() as i64);
    let is_min = builder.ins().icmp(IntCC::Equal, val, min_v);
    trap.emit_trap_if(builder, is_min, TrapCode::INTEGER_OVERFLOW)?;
    Ok(builder.ins().ineg(val))
}

pub fn emit_float_binop_shared(
    builder: &mut FunctionBuilder<'_>,
    op: BinOp,
    scalar: ClifScalar,
    l: Value,
    r: Value,
) -> Result<(Value, ClifScalar), String> {
    match op {
        BinOp::Add => Ok((builder.ins().fadd(l, r), scalar)),
        BinOp::Sub => Ok((builder.ins().fsub(l, r), scalar)),
        BinOp::Mul => Ok((builder.ins().fmul(l, r), scalar)),
        BinOp::Div => Ok((builder.ins().fdiv(l, r), scalar)),
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let cc = match op {
                BinOp::Eq => FloatCC::Equal,
                BinOp::Ne => FloatCC::NotEqual,
                BinOp::Lt => FloatCC::LessThan,
                BinOp::Le => FloatCC::LessThanOrEqual,
                BinOp::Gt => FloatCC::GreaterThan,
                _ => FloatCC::GreaterThanOrEqual,
            };
            let cmp = builder.ins().fcmp(cc, l, r);
            Ok((builder.ins().uextend(types::I64, cmp), ClifScalar::Bool))
        }
        _ => Err(format!("operator `{op}` is unsupported on Float")),
    }
}
