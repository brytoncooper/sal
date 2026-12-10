//! Shared checked integer/float cast lowering for Cranelift JIT and AOT.

use super::checked::TrapSink;
use super::numeric::{ClifScalar, clif_type_of, narrow_i64_to_scalar, widen_int_to_i64};
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{InstBuilder, TrapCode, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module as ClifModule;
use sal_core::numeric::IntWidth;

pub fn emit_checked_int_cast<M: ClifModule>(
    builder: &mut FunctionBuilder<'_>,
    val: Value,
    sw: IntWidth,
    dw: IntWidth,
    trap: &mut TrapSink<'_, '_, M>,
) -> Result<Value, String> {
    if sw == dw {
        return Ok(val);
    }
    if IntWidth::can_widen(sw, dw) {
        let dst_ty = clif_type_of(ClifScalar::Int(dw));
        return Ok(if sw.is_signed() {
            builder.ins().sextend(dst_ty, val)
        } else {
            builder.ins().uextend(dst_ty, val)
        });
    }
    let val64 = widen_int_to_i64(builder, val, ClifScalar::Int(sw));
    match (sw.is_signed(), dw.is_signed()) {
        (true, true) => {
            let lo = builder.ins().iconst(types::I64, dw.min_val() as i64);
            let hi = builder.ins().iconst(types::I64, dw.max_val() as i64);
            let too_lo = builder.ins().icmp(IntCC::SignedLessThan, val64, lo);
            let too_hi = builder.ins().icmp(IntCC::SignedGreaterThan, val64, hi);
            let bad = builder.ins().bor(too_lo, too_hi);
            trap.emit_trap_if(builder, bad, TrapCode::INTEGER_OVERFLOW)?;
        }
        (false, false) | (false, true) => {
            let hi = builder.ins().iconst(types::I64, dw.max_val() as i64);
            let bad = builder.ins().icmp(IntCC::UnsignedGreaterThan, val64, hi);
            trap.emit_trap_if(builder, bad, TrapCode::INTEGER_OVERFLOW)?;
        }
        (true, false) => {
            let neg = builder.ins().icmp_imm_s(IntCC::SignedLessThan, val64, 0);
            let bad = if dw.max_val() < sw.max_val() {
                let hi = builder.ins().iconst(types::I64, dw.max_val() as i64);
                let too_hi = builder.ins().icmp(IntCC::SignedGreaterThan, val64, hi);
                builder.ins().bor(neg, too_hi)
            } else {
                neg
            };
            trap.emit_trap_if(builder, bad, TrapCode::INTEGER_OVERFLOW)?;
        }
    }
    Ok(narrow_i64_to_scalar(builder, val64, ClifScalar::Int(dw)))
}

pub fn float_to_int_bounds_f32(dw: IntWidth) -> (FloatCC, f32, f32) {
    match dw {
        IntWidth::Int8 => (FloatCC::GreaterThan, -129.0, 128.0),
        IntWidth::Int16 => (FloatCC::GreaterThan, -32_769.0, 32_768.0),
        IntWidth::Int32 => (FloatCC::GreaterThanOrEqual, -2_147_483_648.0, 2_147_483_648.0),
        IntWidth::Int64 => (
            FloatCC::GreaterThanOrEqual,
            -9_223_372_036_854_775_808.0,
            9_223_372_036_854_775_808.0,
        ),
        IntWidth::UInt8 => (FloatCC::GreaterThan, -1.0, 256.0),
        IntWidth::UInt16 => (FloatCC::GreaterThan, -1.0, 65_536.0),
        IntWidth::UInt32 => (FloatCC::GreaterThan, -1.0, 4_294_967_296.0),
        IntWidth::UInt64 => (FloatCC::GreaterThan, -1.0, 18_446_744_073_709_551_616.0),
    }
}

pub fn float_to_int_bounds_f64(dw: IntWidth) -> (FloatCC, f64, f64) {
    match dw {
        IntWidth::Int8 => (FloatCC::GreaterThan, -129.0, 128.0),
        IntWidth::Int16 => (FloatCC::GreaterThan, -32_769.0, 32_768.0),
        IntWidth::Int32 => (FloatCC::GreaterThan, -2_147_483_649.0, 2_147_483_648.0),
        IntWidth::Int64 => (
            FloatCC::GreaterThanOrEqual,
            -9_223_372_036_854_775_808.0,
            9_223_372_036_854_775_808.0,
        ),
        IntWidth::UInt8 => (FloatCC::GreaterThan, -1.0, 256.0),
        IntWidth::UInt16 => (FloatCC::GreaterThan, -1.0, 65_536.0),
        IntWidth::UInt32 => (FloatCC::GreaterThan, -1.0, 4_294_967_296.0),
        IntWidth::UInt64 => (FloatCC::GreaterThan, -1.0, 18_446_744_073_709_551_616.0),
    }
}

pub fn emit_checked_float_to_int<M: ClifModule>(
    builder: &mut FunctionBuilder<'_>,
    val: Value,
    is_f32: bool,
    dw: IntWidth,
    trap: &mut TrapSink<'_, '_, M>,
) -> Result<Value, String> {
    let (lo_cc, lo_val, hi_val) = if is_f32 {
        let (cc, lo, hi) = float_to_int_bounds_f32(dw);
        (cc, builder.ins().f32const(lo), builder.ins().f32const(hi))
    } else {
        let (cc, lo, hi) = float_to_int_bounds_f64(dw);
        (cc, builder.ins().f64const(lo), builder.ins().f64const(hi))
    };
    let lo_ok = builder.ins().fcmp(lo_cc, val, lo_val);
    let hi_ok = builder.ins().fcmp(FloatCC::LessThan, val, hi_val);
    let ok = builder.ins().band(lo_ok, hi_ok);
    let bad = builder.ins().icmp_imm_s(IntCC::Equal, ok, 0);
    trap.emit_trap_if(builder, bad, TrapCode::BAD_CONVERSION_TO_INTEGER)?;
    let dst_ty = clif_type_of(ClifScalar::Int(dw));
    let conv_ty = if dw.bit_width() < 32 { types::I32 } else { dst_ty };
    let iv = if dw.is_signed() {
        builder.ins().fcvt_to_sint_sat(conv_ty, val)
    } else {
        builder.ins().fcvt_to_uint_sat(conv_ty, val)
    };
    Ok(if dw.bit_width() < 32 {
        builder.ins().ireduce(dst_ty, iv)
    } else {
        iv
    })
}

pub fn emit_non_dec_cast<M: ClifModule>(
    builder: &mut FunctionBuilder<'_>,
    val: Value,
    src: ClifScalar,
    dst: ClifScalar,
    trap: &mut TrapSink<'_, '_, M>,
) -> Result<Value, String> {
    if src == dst {
        return Ok(val);
    }
    match (src, dst) {
        (ClifScalar::Int(sw), ClifScalar::Int(dw)) => {
            emit_checked_int_cast(builder, val, sw, dw, trap)
        }
        (ClifScalar::Int(sw), ClifScalar::F32 | ClifScalar::F64) => {
            let dst_ty = clif_type_of(dst);
            let wide = if sw.bit_width() < 32 {
                if sw.is_signed() {
                    builder.ins().sextend(types::I32, val)
                } else {
                    builder.ins().uextend(types::I32, val)
                }
            } else {
                val
            };
            Ok(if sw.is_signed() {
                builder.ins().fcvt_from_sint(dst_ty, wide)
            } else {
                builder.ins().fcvt_from_uint(dst_ty, wide)
            })
        }
        (ClifScalar::F32 | ClifScalar::F64, ClifScalar::Int(dw)) => {
            emit_checked_float_to_int(builder, val, src == ClifScalar::F32, dw, trap)
        }
        (ClifScalar::F32, ClifScalar::F64) => Ok(builder.ins().fpromote(types::F64, val)),
        (ClifScalar::F64, ClifScalar::F32) => Ok(builder.ins().fdemote(types::F32, val)),
        (ClifScalar::Bool, ClifScalar::Int(_)) => Ok(narrow_i64_to_scalar(builder, val, dst)),
        (ClifScalar::Int(_), ClifScalar::Bool) => {
            let cmp = builder.ins().icmp_imm_s(IntCC::NotEqual, val, 0);
            Ok(builder.ins().uextend(types::I64, cmp))
        }
        _ if clif_type_of(src) == clif_type_of(dst) => Ok(val),
        _ => Err(format!("unsupported cast from {src:?} to {dst:?}")),
    }
}
