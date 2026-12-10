//! Exact hardware integer widths (`Int8`..`UInt64`), `Float32`/`Float64`, and `Decimal128`
//! Cranelift JIT lowering helpers.

use super::builtins::BuiltinCache;
use super::checked::{ClifTargetMode, TrapSink};
use super::checked_cast::{emit_checked_int_cast, emit_non_dec_cast};
use super::{JitError, unwrap_unit_type};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Type, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module as ClifModule;
use sal_core::ast::{BinOp, TypeExpr};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClifScalar {
    Int(IntWidth),
    F32,
    F64,
    Bool,
    Decimal,
    Bytes,
    Handle,
}

pub fn clif_type_of(scalar: ClifScalar) -> Type {
    match scalar {
        ClifScalar::Int(IntWidth::Int8 | IntWidth::UInt8) => types::I8,
        ClifScalar::Int(IntWidth::Int16 | IntWidth::UInt16) => types::I16,
        ClifScalar::Int(IntWidth::Int32 | IntWidth::UInt32) => types::I32,
        ClifScalar::Int(IntWidth::Int64 | IntWidth::UInt64)
        | ClifScalar::Bool
        | ClifScalar::Decimal
        | ClifScalar::Bytes
        | ClifScalar::Handle => types::I64,
        ClifScalar::F32 => types::F32,
        ClifScalar::F64 => types::F64,
    }
}

pub fn scalar_of_type_expr(
    ty: &TypeExpr,
    units: &BTreeMap<String, TypeExpr>,
) -> ClifScalar {
    match unwrap_unit_type(ty, units) {
        TypeExpr::Named(name) => {
            if let Some(w) = IntWidth::from_type_name(name) {
                return ClifScalar::Int(w);
            }
            match name.as_str() {
                "Float32" => ClifScalar::F32,
                "Float" | "Float64" => ClifScalar::F64,
                "Bool" => ClifScalar::Bool,
                "Decimal" => ClifScalar::Decimal,
                "Bytes" => ClifScalar::Bytes,
                _ => ClifScalar::Handle,
            }
        }
        TypeExpr::Generic { .. } | TypeExpr::Array { .. } => ClifScalar::Handle,
    }
}

pub fn lower_zero_scalar(builder: &mut FunctionBuilder<'_>, scalar: ClifScalar) -> Value {
    match scalar {
        ClifScalar::F32 => builder.ins().f32const(0.0),
        ClifScalar::F64 => builder.ins().f64const(0.0),
        _ => builder.ins().iconst(clif_type_of(scalar), 0),
    }
}

pub fn widen_int_to_i64(
    builder: &mut FunctionBuilder<'_>,
    val: Value,
    scalar: ClifScalar,
) -> Value {
    match scalar {
        ClifScalar::Int(w) if w.bit_width() < 64 => {
            if w.is_signed() {
                builder.ins().sextend(types::I64, val)
            } else {
                builder.ins().uextend(types::I64, val)
            }
        }
        _ => val,
    }
}

pub fn narrow_i64_to_scalar(
    builder: &mut FunctionBuilder<'_>,
    val: Value,
    scalar: ClifScalar,
) -> Value {
    match scalar {
        ClifScalar::Int(w) if w.bit_width() < 64 => {
            builder.ins().ireduce(clif_type_of(scalar), val)
        }
        _ => val,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn lower_decimal_binop<M: ClifModule>(
    mode: ClifTargetMode,
    fn_name: &str,
    ret_clif_ty: Type,
    op: BinOp,
    l: Value,
    r: Value,
    builder: &mut FunctionBuilder<'_>,
    jit_module: &mut M,
    builtins: &mut BuiltinCache,
) -> Result<(Value, ClifScalar), JitError> {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            let sym = match op {
                BinOp::Add => "sal_rt_dec_add",
                BinOp::Sub => "sal_rt_dec_sub",
                _ => "sal_rt_dec_mul",
            };
            let out = builtins.call_rt_i64(fn_name, sym, &[l, r], builder, jit_module)?;
            let mut trap = TrapSink { mode, fn_name, ret_clif_ty, module: jit_module, builtins };
            trap.emit_bail_if_arith_error(builder).map_err(|message| JitError::Lower {
                function: fn_name.to_string(),
                message,
            })?;
            Ok((out, ClifScalar::Decimal))
        }
        BinOp::Eq => Ok((
            builtins.call_rt_i64(fn_name, "sal_rt_dec_eq", &[l, r], builder, jit_module)?,
            ClifScalar::Bool,
        )),
        BinOp::Ne => {
            let eq = builtins.call_rt_i64(fn_name, "sal_rt_dec_eq", &[l, r], builder, jit_module)?;
            let ne = builder.ins().icmp_imm_s(IntCC::Equal, eq, 0);
            Ok((builder.ins().uextend(types::I64, ne), ClifScalar::Bool))
        }
        BinOp::Lt => Ok((
            builtins.call_rt_i64(fn_name, "sal_rt_dec_lt", &[l, r], builder, jit_module)?,
            ClifScalar::Bool,
        )),
        BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let cmp =
                builtins.call_rt_i64(fn_name, "sal_rt_dec_cmp", &[l, r], builder, jit_module)?;
            let flag = match op {
                BinOp::Gt => builder.ins().icmp_imm_s(IntCC::Equal, cmp, 1),
                BinOp::Ge => builder.ins().icmp_imm_s(IntCC::SignedGreaterThanOrEqual, cmp, 0),
                _ => {
                    let is_lt = builder.ins().icmp_imm_s(IntCC::Equal, cmp, -1);
                    let is_eq = builder.ins().icmp_imm_s(IntCC::Equal, cmp, 0);
                    builder.ins().bor(is_lt, is_eq)
                }
            };
            Ok((builder.ins().uextend(types::I64, flag), ClifScalar::Bool))
        }
        _ => Err(JitError::Lower {
            function: fn_name.to_string(),
            message: format!("operator `{op}` is unsupported on Decimal"),
        }),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn lower_numeric_cast<M: ClifModule>(
    mode: ClifTargetMode,
    fn_name: &str,
    ret_clif_ty: Type,
    val: Value,
    src: ClifScalar,
    dst: ClifScalar,
    builder: &mut FunctionBuilder<'_>,
    jit_module: &mut M,
    builtins: &mut BuiltinCache,
) -> Result<(Value, ClifScalar), JitError> {
    if src == dst {
        return Ok((val, dst));
    }
    let map_err = |message: String| JitError::Lower {
        function: fn_name.to_string(),
        message,
    };
    let converted = match (src, dst) {
        (ClifScalar::Int(IntWidth::UInt64), ClifScalar::Decimal) => {
            let h = builtins.call_rt_i64(fn_name, "sal_rt_dec_from_u64", &[val], builder, jit_module)?;
            let mut trap = TrapSink { mode, fn_name, ret_clif_ty, module: jit_module, builtins };
            trap.emit_bail_if_arith_error(builder).map_err(map_err)?;
            h
        }
        (ClifScalar::Int(_), ClifScalar::Decimal) => {
            let wide = widen_int_to_i64(builder, val, src);
            let h = builtins.call_rt_i64(fn_name, "sal_rt_dec_from_int", &[wide], builder, jit_module)?;
            let mut trap = TrapSink { mode, fn_name, ret_clif_ty, module: jit_module, builtins };
            trap.emit_bail_if_arith_error(builder).map_err(map_err)?;
            h
        }
        (ClifScalar::Decimal, ClifScalar::Int(dw)) => {
            let (sym, src_w) = if dw.is_signed() {
                ("sal_rt_dec_to_int", IntWidth::Int64)
            } else {
                ("sal_rt_dec_to_u64", IntWidth::UInt64)
            };
            let raw = builtins.call_rt_i64(fn_name, sym, &[val], builder, jit_module)?;
            let mut trap = TrapSink { mode, fn_name, ret_clif_ty, module: jit_module, builtins };
            trap.emit_bail_if_arith_error(builder).map_err(&map_err)?;
            emit_checked_int_cast(builder, raw, src_w, dw, &mut trap).map_err(map_err)?
        }
        (ClifScalar::F32 | ClifScalar::F64, ClifScalar::Decimal) => {
            let f64_val = if src == ClifScalar::F32 {
                builder.ins().fpromote(types::F64, val)
            } else {
                val
            };
            let h = builtins.call_rt_f64_to_i64(
                fn_name,
                "sal_rt_dec_from_f64",
                f64_val,
                builder,
                jit_module,
            )?;
            let mut trap = TrapSink { mode, fn_name, ret_clif_ty, module: jit_module, builtins };
            trap.emit_bail_if_arith_error(builder).map_err(map_err)?;
            h
        }
        (ClifScalar::Decimal, ClifScalar::F32 | ClifScalar::F64) => {
            let f64_val =
                builtins.call_rt_i64_to_f64(fn_name, "sal_rt_dec_to_f64", val, builder, jit_module)?;
            if dst == ClifScalar::F32 {
                builder.ins().fdemote(types::F32, f64_val)
            } else {
                f64_val
            }
        }
        _ => {
            let mut trap = TrapSink { mode, fn_name, ret_clif_ty, module: jit_module, builtins };
            emit_non_dec_cast(builder, val, src, dst, &mut trap).map_err(map_err)?
        }
    };
    Ok((converted, dst))
}
