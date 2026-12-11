//! Checked integer arithmetic and negation for WebAssembly 1.0
//! (`unreachable` trap on overflow, div-by-zero, or `MIN / -1` / `MIN % -1`).

use super::encode::CodeBuf;
use super::lower::WasmEmitter;
use super::numeric::{WasmScalar, emit_int_cmp};
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;

pub fn trap_if_top(code: &mut CodeBuf) {
    code.if_void();
    code.unreachable();
    code.end();
}

pub fn emit_sub64_checked_arith(emitter: &mut WasmEmitter<'_>, op: BinOp, w: IntWidth) {
    let signed = w.is_signed();
    let (a, b, r) = emitter.scratch_i64_triple();
    let c = &mut emitter.code;
    c.op(if signed { 0xAC } else { 0xAD });
    c.local_set(b);
    c.op(if signed { 0xAC } else { 0xAD });
    c.local_set(a);
    if signed {
        c.local_get(a);
        c.local_get(b);
        c.op(match op { BinOp::Add => 0x7C, BinOp::Sub => 0x7D, _ => 0x7E });
        c.local_set(r);
        c.local_get(r);
        c.i64_const(w.min_val() as i64);
        c.op(0x53);
        c.local_get(r);
        c.i64_const(w.max_val() as i64);
        c.op(0x55);
        c.op(0x72);
        trap_if_top(c);
        c.local_get(r);
        c.op(0xA7);
    } else if matches!(op, BinOp::Sub) {
        c.local_get(a);
        c.local_get(b);
        c.op(0x54);
        trap_if_top(c);
        c.local_get(a);
        c.local_get(b);
        c.op(0x7D);
        c.op(0xA7);
    } else {
        c.local_get(a);
        c.local_get(b);
        c.op(if matches!(op, BinOp::Add) { 0x7C } else { 0x7E });
        c.local_set(r);
        c.local_get(r);
        c.i64_const(w.max_val() as i64);
        c.op(0x56);
        trap_if_top(c);
        c.local_get(r);
        c.op(0xA7);
    }
}

pub fn emit_i64_mul_checked(c: &mut CodeBuf, a: u32, b: u32, r: u32, div_op: u8) {
    c.local_get(a);
    c.local_get(b);
    c.op(0x7E);
    c.local_set(r);
    c.local_get(a);
    c.i64_const(0);
    c.op(0x52);
    c.if_void();
    c.local_get(r);
    c.local_get(a);
    c.op(div_op);
    c.local_get(b);
    c.op(0x52);
    trap_if_top(c);
    c.end();
    c.local_get(r);
}

pub fn emit_i64_signed_arith(emitter: &mut WasmEmitter<'_>, op: BinOp) {
    let (a, b, r) = emitter.scratch_i64_triple();
    let c = &mut emitter.code;
    c.local_set(b);
    c.local_set(a);
    match op {
        BinOp::Add => {
            c.local_get(a);
            c.local_get(b);
            c.op(0x7C);
            c.local_set(r);
            c.local_get(r);
            c.local_get(a);
            c.op(0x85);
            c.local_get(r);
            c.local_get(b);
            c.op(0x85);
            c.op(0x83);
            c.i64_const(0);
            c.op(0x53);
            trap_if_top(c);
            c.local_get(r);
        }
        BinOp::Sub => {
            c.local_get(a);
            c.local_get(b);
            c.op(0x7D);
            c.local_set(r);
            c.local_get(a);
            c.local_get(b);
            c.op(0x85);
            c.local_get(a);
            c.local_get(r);
            c.op(0x85);
            c.op(0x83);
            c.i64_const(0);
            c.op(0x53);
            trap_if_top(c);
            c.local_get(r);
        }
        _ => emit_i64_mul_checked(c, a, b, r, 0x7F),
    }
}

pub fn emit_i64_unsigned_arith(emitter: &mut WasmEmitter<'_>, op: BinOp) {
    let (a, b, r) = emitter.scratch_i64_triple();
    let c = &mut emitter.code;
    c.local_set(b);
    c.local_set(a);
    match op {
        BinOp::Add => {
            c.local_get(a);
            c.local_get(b);
            c.op(0x7C);
            c.local_set(r);
            c.local_get(r);
            c.local_get(a);
            c.op(0x54);
            trap_if_top(c);
            c.local_get(r);
        }
        BinOp::Sub => {
            c.local_get(a);
            c.local_get(b);
            c.op(0x54);
            trap_if_top(c);
            c.local_get(a);
            c.local_get(b);
            c.op(0x7D);
        }
        _ => emit_i64_mul_checked(c, a, b, r, 0x80),
    }
}

pub fn emit_checked_div_rem_wasm(emitter: &mut WasmEmitter<'_>, op: BinOp, w: IntWidth) {
    let signed = w.is_signed();
    if w.bit_width() <= 32 {
        let (a, b) = emitter.scratch_i32_pair();
        let c = &mut emitter.code;
        c.local_set(b);
        c.local_set(a);
        c.local_get(b);
        c.op(0x45);
        trap_if_top(c);
        if signed {
            c.local_get(a);
            c.i32_const(w.min_val() as i32);
            c.op(0x46);
            c.local_get(b);
            c.i32_const(-1);
            c.op(0x46);
            c.op(0x71);
            trap_if_top(c);
        }
        c.local_get(a);
        c.local_get(b);
        c.op(match (op, signed) {
            (BinOp::Div, true) => 0x6D,
            (BinOp::Div, false) => 0x6E,
            (BinOp::Rem, true) => 0x6F,
            _ => 0x70,
        });
    } else {
        let (a, b, _) = emitter.scratch_i64_triple();
        let c = &mut emitter.code;
        c.local_set(b);
        c.local_set(a);
        c.local_get(b);
        c.op(0x50);
        trap_if_top(c);
        if signed {
            c.local_get(a);
            c.i64_const(i64::MIN);
            c.op(0x51);
            c.local_get(b);
            c.i64_const(-1);
            c.op(0x51);
            c.op(0x71);
            trap_if_top(c);
        }
        c.local_get(a);
        c.local_get(b);
        c.op(match (op, signed) {
            (BinOp::Div, true) => 0x7F,
            (BinOp::Div, false) => 0x80,
            (BinOp::Rem, true) => 0x81,
            _ => 0x82,
        });
    }
}

pub fn emit_checked_wasm_int_binop(
    emitter: &mut WasmEmitter<'_>,
    op: BinOp,
    w: IntWidth,
) -> Result<WasmScalar, &'static str> {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            if w.bit_width() <= 32 {
                emit_sub64_checked_arith(emitter, op, w);
            } else if w.is_signed() {
                emit_i64_signed_arith(emitter, op);
            } else {
                emit_i64_unsigned_arith(emitter, op);
            }
            Ok(WasmScalar::Int(w))
        }
        BinOp::Div | BinOp::Rem => {
            emit_checked_div_rem_wasm(emitter, op, w);
            Ok(WasmScalar::Int(w))
        }
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            emit_int_cmp(&mut emitter.code, op, w);
            Ok(WasmScalar::Bool)
        }
        BinOp::And | BinOp::Or => Err("logical op handled via short-circuit"),
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => Err("bitwise operators are not lowered to WebAssembly yet"),
    }
}

pub fn emit_checked_wasm_int_neg(
    emitter: &mut WasmEmitter<'_>,
    w: IntWidth,
) -> Result<WasmScalar, &'static str> {
    if !w.is_signed() {
        return Err("cannot negate unsigned integer in WebAssembly 1.0");
    }
    if w.bit_width() <= 32 {
        let (a, _) = emitter.scratch_i32_pair();
        let c = &mut emitter.code;
        c.local_set(a);
        c.local_get(a);
        c.i32_const(w.min_val() as i32);
        c.op(0x46);
        trap_if_top(c);
        c.i32_const(0);
        c.local_get(a);
        c.op(0x6B);
    } else {
        let (a, _, _) = emitter.scratch_i64_triple();
        let c = &mut emitter.code;
        c.local_set(a);
        c.local_get(a);
        c.i64_const(i64::MIN);
        c.op(0x51);
        trap_if_top(c);
        c.i64_const(0);
        c.local_get(a);
        c.op(0x7D);
    }
    Ok(WasmScalar::Int(w))
}
