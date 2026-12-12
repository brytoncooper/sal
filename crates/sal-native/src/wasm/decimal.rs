//! Exact base-10 `Decimal128` WebAssembly 1.0 lowering via `"env"` host imports (including
//! `sal_rt_dec_hash` for structural hashing), arithmetic error trap checks, and recursive
//! frame-scoped handle cleanup over `SAL-MIR` types.

use super::encode::{FuncType, ValType};
use super::layout::RetShape;
use super::lower::{Binding, MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, emit_checked_wasm_int_cast};
use super::WasmError;
use sal_mir::mir::{MirDecFrame, MirType};
use sal_core::ast::BinOp;
use sal_core::numeric::{Decimal128, IntWidth};

const DEC_SPLIT_BASE: i128 = 1_000_000_000_000_000_000;

/// `Decimal128` runtime builtins a WebAssembly 1.0 build imports from `"env"`.
const DEC_BUILTINS: [&str; 9] = [
    "sal_rt_dec_from_int", "sal_rt_dec_from_scaled", "sal_rt_dec_add", "sal_rt_dec_sub", "sal_rt_dec_mul",
    "sal_rt_dec_eq", "sal_rt_dec_lt", "sal_rt_dec_mantissa", "sal_rt_dec_scale",
];

/// `true` for the `sal_rt_*` builtins WebAssembly 1.0 builds import (the `Decimal128` set).
pub fn is_wasm_dec_symbol(symbol: &str) -> bool {
    DEC_BUILTINS.contains(&symbol)
}

pub fn rt_import_signature(name: &str) -> Option<FuncType> {
    let (params, results) = match name {
        "sal_rt_has_arith_error" | "sal_rt_dec_mark" | "sal_rt_live_allocations" => {
            (vec![], vec![ValType::I64])
        }
        "sal_rt_dec_from_int" | "sal_rt_dec_from_u64" | "sal_rt_dec_neg"
        | "sal_rt_dec_mantissa" | "sal_rt_dec_scale" | "sal_rt_dec_to_int"
        | "sal_rt_dec_to_u64" | "sal_rt_dec_drop" | "sal_rt_dec_keep" => {
            (vec![ValType::I64], vec![ValType::I64])
        }
        "sal_rt_dec_from_scaled" | "sal_rt_dec_add" | "sal_rt_dec_sub" | "sal_rt_dec_mul"
        | "sal_rt_dec_eq" | "sal_rt_dec_lt" | "sal_rt_dec_cmp" | "sal_rt_dec_release_from"
        | "sal_rt_dec_hash" => {
            (vec![ValType::I64, ValType::I64], vec![ValType::I64])
        }
        "sal_rt_dec_from_f64" => (vec![ValType::F64], vec![ValType::I64]),
        "sal_rt_dec_to_f64" => (vec![ValType::I64], vec![ValType::F64]),
        _ => return None,
    };
    Some(FuncType { params, results })
}

pub fn emit_check_arith_error(emitter: &mut WasmEmitter<'_>) {
    emitter.call_rt("sal_rt_has_arith_error");
    emitter.code.i64_const(0);
    emitter.code.op(0x52);
    emitter.code.if_void();
    emitter.emit_trap_cleanup();
    emitter.code.end();
}

pub fn emit_dec_from_i128(emitter: &mut WasmEmitter<'_>, mantissa: i128, scale: u8) {
    if let Ok(m64) = i64::try_from(mantissa) {
        emitter.code.i64_const(m64);
        if scale == 0 {
            emitter.call_rt("sal_rt_dec_from_int");
        } else {
            emitter.code.i64_const(i64::from(scale));
            emitter.call_rt("sal_rt_dec_from_scaled");
        }
        emit_check_arith_error(emitter);
        return;
    }
    let (hi, lo) = ((mantissa / DEC_SPLIT_BASE) as i64, (mantissa % DEC_SPLIT_BASE) as i64);
    emitter.code.i64_const(hi);
    emitter.call_rt("sal_rt_dec_from_int");
    emit_check_arith_error(emitter);
    emitter.code.i64_const(DEC_SPLIT_BASE as i64);
    emitter.code.i64_const(i64::from(scale));
    emitter.call_rt("sal_rt_dec_from_scaled");
    emit_check_arith_error(emitter);
    emitter.call_rt("sal_rt_dec_mul");
    emit_check_arith_error(emitter);
    if lo != 0 {
        emitter.code.i64_const(lo);
        emitter.code.i64_const(i64::from(scale));
        emitter.call_rt("sal_rt_dec_from_scaled");
        emit_check_arith_error(emitter);
        emitter.call_rt("sal_rt_dec_add");
        emit_check_arith_error(emitter);
    }
}

/// Materializes the exact base-10 literal `raw` (an out-of-range literal traps at runtime).
pub fn emit_dec_lit(emitter: &mut WasmEmitter<'_>, raw: &str) {
    if let Ok(dec) = Decimal128::parse_str(raw) {
        emit_dec_from_i128(emitter, dec.mantissa(), dec.scale());
    } else {
        emitter.code.i64_const(0);
        emitter.code.i64_const(29);
        emitter.call_rt("sal_rt_dec_from_scaled");
        emit_check_arith_error(emitter);
    }
}

pub fn emit_dec_neg(emitter: &mut WasmEmitter<'_>) {
    emitter.call_rt("sal_rt_dec_neg");
    emit_check_arith_error(emitter);
}

pub fn emit_dec_binop(
    emitter: &mut WasmEmitter<'_>,
    op: BinOp,
) -> Result<WasmScalar, &'static str> {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            let sym = match op {
                BinOp::Add => "sal_rt_dec_add",
                BinOp::Sub => "sal_rt_dec_sub",
                _ => "sal_rt_dec_mul",
            };
            emitter.call_rt(sym);
            emit_check_arith_error(emitter);
            Ok(WasmScalar::Decimal)
        }
        BinOp::Eq => { emitter.call_rt("sal_rt_dec_eq"); Ok(WasmScalar::Bool) }
        BinOp::Ne => {
            emitter.call_rt("sal_rt_dec_eq");
            emitter.code.op(0x50);
            emitter.code.op(0xAD);
            Ok(WasmScalar::Bool)
        }
        BinOp::Lt => { emitter.call_rt("sal_rt_dec_lt"); Ok(WasmScalar::Bool) }
        BinOp::Gt | BinOp::Ge => {
            emitter.call_rt("sal_rt_dec_cmp");
            emitter.code.i64_const(i64::from(matches!(op, BinOp::Gt)));
            emitter.code.op(if matches!(op, BinOp::Gt) { 0x51 } else { 0x59 });
            emitter.code.op(0xAD);
            Ok(WasmScalar::Bool)
        }
        BinOp::Le => {
            let (cmp, _, _) = emitter.scratch_i64_triple();
            emitter.call_rt("sal_rt_dec_cmp");
            emitter.code.local_set(cmp);
            emitter.code.local_get(cmp);
            emitter.code.i64_const(-1);
            emitter.code.op(0x51);
            emitter.code.local_get(cmp);
            emitter.code.i64_const(0);
            emitter.code.op(0x51);
            emitter.code.op(0x72);
            emitter.code.op(0xAD);
            Ok(WasmScalar::Bool)
        }
        _ => Err("operator is unsupported on exact Decimal in WebAssembly 1.0"),
    }
}

pub fn emit_dec_cast(emitter: &mut WasmEmitter<'_>, src: WasmScalar, dst: WasmScalar) {
    match (src, dst) {
        (WasmScalar::Int(IntWidth::UInt64), WasmScalar::Decimal) => {
            emitter.call_rt("sal_rt_dec_from_u64");
            emit_check_arith_error(emitter);
        }
        (WasmScalar::Int(sw), WasmScalar::Decimal) => {
            if sw.bit_width() <= 32 {
                emitter.code.op(if sw.is_signed() { 0xAC } else { 0xAD });
            }
            emitter.call_rt("sal_rt_dec_from_int");
            emit_check_arith_error(emitter);
        }
        (WasmScalar::Decimal, WasmScalar::Int(dw)) => {
            let (sym, src_w) = if dw.is_signed() {
                ("sal_rt_dec_to_int", IntWidth::Int64)
            } else {
                ("sal_rt_dec_to_u64", IntWidth::UInt64)
            };
            emitter.call_rt(sym);
            emit_check_arith_error(emitter);
            emit_checked_wasm_int_cast(emitter, src_w, dw);
        }
        (WasmScalar::F32 | WasmScalar::F64, WasmScalar::Decimal) => {
            if src == WasmScalar::F32 { emitter.code.op(0xBB); }
            emitter.call_rt("sal_rt_dec_from_f64");
            emit_check_arith_error(emitter);
        }
        (WasmScalar::Decimal, WasmScalar::F32 | WasmScalar::F64) => {
            emitter.call_rt("sal_rt_dec_to_f64");
            if dst == WasmScalar::F32 { emitter.code.op(0xB6); }
        }
        (WasmScalar::Decimal, WasmScalar::Bool) => {
            emit_dec_from_i128(emitter, 0, 0);
            emitter.call_rt("sal_rt_dec_eq");
            emitter.code.op(0x50);
            emitter.code.op(0xAD);
        }
        _ => {}
    }
}

// @sace-calls emit_keep_decimals
// @sace-calls wasm_tag_bytes
// @sace-calls wasm_load_mem
/// Marks every `Decimal128` handle stored in the value of type `ty` at `loc` as surviving.
fn emit_keep_decimals(emitter: &mut WasmEmitter<'_>, ty: &MirType, loc: &MemLoc) -> Result<(), WasmError> {
    let mir = emitter.mir;
    if !mir.contains_decimal(ty) {
        return Ok(());
    }
    match ty {
        MirType::Decimal => {
            let off = emitter.push_loc_base(loc, 0);
            emitter.code.load_val(ValType::I64, off);
            emitter.call_rt("sal_rt_dec_keep");
            emitter.code.drop_();
        }
        MirType::Record(n) => {
            for f in mir.records.get(n).into_iter().flat_map(|r| &r.fields) {
                emit_keep_decimals(emitter, &f.ty, &loc.add_offset(f.offset))?;
            }
        }
        MirType::Choice(n) => {
            let off = emitter.push_loc_base(loc, 0);
            let tag_bytes = emitter.wasm_tag_bytes(ty);
            emitter.code.wasm_load_mem(ValType::I64, tag_bytes, off);
            let tag = emitter.fresh_local(ValType::I64);
            emitter.code.local_set(tag);
            for v in mir.choices.get(n).into_iter().flat_map(|c| &c.variants) {
                if !v.fields.iter().any(|f| mir.contains_decimal(&f.ty)) {
                    continue;
                }
                emitter.code.local_get(tag);
                emitter.code.i64_const(v.tag);
                emitter.code.op(0x51);
                emitter.code.if_void();
                for f in &v.fields {
                    emit_keep_decimals(emitter, &f.ty, &loc.add_offset(f.offset))?;
                }
                emitter.code.end();
            }
        }
        MirType::Array(elem, len) => {
            let stride = mir.size_of(elem);
            for idx in (0u32..).take(*len) {
                emit_keep_decimals(emitter, elem, &loc.add_offset(idx * stride))?;
            }
        }
        _ => {}
    }
    Ok(())
}

// @sace-calls emit_keep_decimals
/// Releases this frame's `Decimal128` handles on exit, keeping `edit` parameter decimals, a
/// written `sret` result, and (for `KeepReturn`) the returned handle in `keep_ret_local`.
pub fn emit_dec_frame_release(
    emitter: &mut WasmEmitter<'_>,
    keep_ret_local: Option<u32>,
    has_value: bool,
) -> Result<(), WasmError> {
    let Some(mark) = emitter.dec_mark else { return Ok(()); };
    let f = emitter.f;
    if has_value
        && emitter.ret == RetShape::Sret
        && let Some(sret_idx) = emitter.sret_local
    {
        emit_keep_decimals(emitter, &f.ret, &MemLoc::PtrLocal { idx: sret_idx, offset: 0 })?;
    }
    for name in &f.keep_decimals {
        let (ty, loc) = match emitter.locals.get(name).cloned() {
            Some(Binding::EditScalar { addr_local, .. }) => (MirType::Decimal, MemLoc::PtrLocal { idx: addr_local, offset: 0 }),
            Some(Binding::Mem { ty, loc }) => (ty, loc),
            _ => continue,
        };
        emit_keep_decimals(emitter, &ty, &loc)?;
    }
    emitter.code.local_get(mark);
    match keep_ret_local {
        Some(ret_idx) if f.dec_frame == MirDecFrame::KeepReturn => emitter.code.local_get(ret_idx),
        _ => emitter.code.i64_const(-1),
    }
    emitter.call_rt("sal_rt_dec_release_from");
    emitter.code.drop_();
    Ok(())
}
