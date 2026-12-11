//! Exact base-10 `Decimal128` WebAssembly 1.0 lowering via `"env"` host imports,
//! arithmetic error trap checks, and recursive frame-scoped handle cleanup.

use super::encode::{FuncType, ValType};
use super::lower::{MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, emit_checked_wasm_int_cast};
use super::{AggKind, RetShape, WasmError, WasmType};
use sal_core::ast::{BinOp, Expr, Item, Module, Stmt, TypeExpr};
use sal_core::numeric::{Decimal128, IntWidth};

const DEC_SPLIT_BASE: i128 = 1_000_000_000_000_000_000;
const ONE_INT: &[WasmScalar] = &[WasmScalar::Int(IntWidth::Int64)];
const TWO_INTS: &[WasmScalar] = &[WasmScalar::Int(IntWidth::Int64), WasmScalar::Int(IntWidth::Int64)];
const ONE_DEC: &[WasmScalar] = &[WasmScalar::Decimal];
const TWO_DECS: &[WasmScalar] = &[WasmScalar::Decimal, WasmScalar::Decimal];

#[derive(Debug, Clone, Copy)]
pub struct DecBuiltinSpec {
    pub symbol: &'static str,
    pub params: &'static [WasmScalar],
    pub ret: WasmScalar,
    pub fallible: bool,
}

pub fn decimal_builtin_spec(name: &str) -> Option<DecBuiltinSpec> {
    let (symbol, params, ret, fallible) = match name {
        "decimalFromInt" => ("sal_rt_dec_from_int", ONE_INT, WasmScalar::Decimal, true),
        "decimalFromScaled" => ("sal_rt_dec_from_scaled", TWO_INTS, WasmScalar::Decimal, true),
        "decimalAdd" => ("sal_rt_dec_add", TWO_DECS, WasmScalar::Decimal, true),
        "decimalSub" => ("sal_rt_dec_sub", TWO_DECS, WasmScalar::Decimal, true),
        "decimalMul" => ("sal_rt_dec_mul", TWO_DECS, WasmScalar::Decimal, true),
        "decimalEquals" => ("sal_rt_dec_eq", TWO_DECS, WasmScalar::Bool, false),
        "decimalLessThan" => ("sal_rt_dec_lt", TWO_DECS, WasmScalar::Bool, false),
        "decimalMantissa" => ("sal_rt_dec_mantissa", ONE_DEC, WasmScalar::Int(IntWidth::Int64), true),
        "decimalScale" => ("sal_rt_dec_scale", ONE_DEC, WasmScalar::Int(IntWidth::Int64), false),
        _ => return None,
    };
    Some(DecBuiltinSpec { symbol, params, ret, fallible })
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

fn ty_mentions_dec(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(name) => name == "Decimal",
        TypeExpr::Generic { args, .. } => args.iter().any(ty_mentions_dec),
        TypeExpr::Array { elem, .. } => ty_mentions_dec(elem),
    }
}

fn expr_mentions_dec(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(_, _) | Expr::FloatLit(_, _, _) | Expr::BoolLit(_, _)
        | Expr::StrLit(_, _) | Expr::Var(_, _) => false,
        Expr::UnitWrap { expr, .. } | Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. } | Expr::Old { expr, .. }
        | Expr::Try { expr, .. } => expr_mentions_dec(expr),
        Expr::Cast { expr, ty, .. } => ty_mentions_dec(ty) || expr_mentions_dec(expr),
        Expr::Binary { lhs, rhs, .. } => expr_mentions_dec(lhs) || expr_mentions_dec(rhs),
        Expr::Call { callee, args, .. } => {
            callee.starts_with("decimal")
                || callee.starts_with("sal_rt_dec_")
                || args.iter().any(|a| expr_mentions_dec(&a.expr))
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_mentions_dec(receiver) || args.iter().any(|a| expr_mentions_dec(&a.expr))
        }
        // @sace-calls stmts_mention_dec
        Expr::If { cond, then_body, else_body, .. } => {
            expr_mentions_dec(cond) || stmts_mention_dec(then_body) || stmts_mention_dec(else_body)
        }
        Expr::Match { scrutinee, arms, .. } => {
            expr_mentions_dec(scrutinee) || arms.iter().any(|arm| stmts_mention_dec(&arm.body))
        }
        Expr::ArrayLit { elements, .. } => elements.iter().any(expr_mentions_dec),
    }
}

fn stmts_mention_dec(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Let { ty, value, .. } => {
            ty.as_ref().is_some_and(ty_mentions_dec) || expr_mentions_dec(value)
        }
        Stmt::Assign { target, value, .. } => expr_mentions_dec(target) || expr_mentions_dec(value),
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_mentions_dec(cond) || stmts_mention_dec(then_body) || stmts_mention_dec(else_body)
        }
        Stmt::While { cond, body, .. } => expr_mentions_dec(cond) || stmts_mention_dec(body),
        Stmt::ForRange { start, end, body, .. } => {
            expr_mentions_dec(start) || expr_mentions_dec(end) || stmts_mention_dec(body)
        }
        Stmt::Break(_) | Stmt::Continue(_) => false,
        Stmt::Match { scrutinee, arms, .. } => {
            expr_mentions_dec(scrutinee) || arms.iter().any(|a| stmts_mention_dec(&a.body))
        }
        Stmt::Return { value, .. } => value.as_ref().is_some_and(expr_mentions_dec),
        Stmt::Expr { expr, .. } => expr_mentions_dec(expr),
    })
}

pub fn wasm_module_uses_decimal(module: &Module) -> bool {
    module.items.iter().any(|item| match item {
        Item::Unit(u) => ty_mentions_dec(&u.base),
        Item::Record(r) => r.fields.iter().any(|f| ty_mentions_dec(&f.ty)),
        Item::Choice(c) => c.variants.iter().any(|v| v.fields.iter().any(|f| ty_mentions_dec(&f.ty))),
        Item::Fn(f) => {
            f.sig.params.iter().any(|p| ty_mentions_dec(&p.ty))
                || ty_mentions_dec(&f.sig.ret)
                || stmts_mention_dec(&f.body)
                || f.contracts.iter().any(|c| match c {
                    sal_core::ast::ContractClause::Requires(e, _)
                    | sal_core::ast::ContractClause::Ensures(e, _) => expr_mentions_dec(e),
                })
        }
        Item::ExternFn(sig) => {
            sig.name.starts_with("sal_rt_dec_")
                || sig.params.iter().any(|p| ty_mentions_dec(&p.ty))
                || ty_mentions_dec(&sig.ret)
        }
        Item::Interface(_) | Item::Test(_) => false,
    })
}

pub fn emit_check_arith_error(emitter: &mut WasmEmitter<'_>) {
    emitter.call_rt("sal_rt_has_arith_error");
    emitter.code.i64_const(0);
    emitter.code.op(0x52);
    emitter.code.if_void();
    emitter.emit_wasm_trap_cleanup();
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

pub fn emit_dec_str_lit(emitter: &mut WasmEmitter<'_>, raw: &str, neg: bool) {
    let parsed = if neg { Decimal128::parse_str(&format!("-{raw}")) } else { Decimal128::parse_str(raw) };
    match parsed {
        Ok(dec) => emit_dec_from_i128(emitter, dec.mantissa(), dec.scale()),
        Err(_) => {
            emitter.code.i64_const(0);
            emitter.code.i64_const(29);
            emitter.call_rt("sal_rt_dec_from_scaled");
            emit_check_arith_error(emitter);
        }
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
            emitter.code.i64_const(if matches!(op, BinOp::Gt) { 1 } else { 0 });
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

fn emit_keep_type_decimals(
    emitter: &mut WasmEmitter<'_>,
    ty: &WasmType,
    loc: &MemLoc,
) -> Result<(), WasmError> {
    if !emitter.env.type_contains_decimal(ty) {
        return Ok(());
    }
    match ty {
        WasmType::Scalar(WasmScalar::Decimal) => {
            let off = emitter.push_loc_base(loc, 0)?;
            emitter.code.load_val(ValType::I64, off);
            emitter.call_rt("sal_rt_dec_keep");
            emitter.code.drop_();
            Ok(())
        }
        WasmType::Agg(sub) => emit_keep_agg_decimals(emitter, sub, loc),
        WasmType::Scalar(_) => Ok(()),
    }
}

fn emit_keep_agg_decimals(
    emitter: &mut WasmEmitter<'_>,
    kind: &AggKind,
    loc: &MemLoc,
) -> Result<(), WasmError> {
    if !emitter.env.agg_contains_decimal(kind) {
        return Ok(());
    }
    match kind {
        AggKind::Record(rname) => {
            for (_, slot) in emitter.env.shapes.get(rname).map(|s| s.order.clone()).unwrap_or_default() {
                emit_keep_type_decimals(emitter, &slot.ty, &loc.add_offset(slot.offset))?;
            }
        }
        AggKind::Choice(cname) => {
            let variants = emitter.env.choices.get(cname).map(|c| c.variants.clone()).unwrap_or_default();
            let tag_off = emitter.push_loc_base(loc, 0)?;
            emitter.code.load_val(ValType::I64, tag_off);
            let tag_local = emitter.fresh_local(ValType::I64);
            emitter.code.local_set(tag_local);
            for v in variants {
                let dec_slots: Vec<_> = v.order.into_iter().filter(|(_, s)| emitter.env.type_contains_decimal(&s.ty)).collect();
                if dec_slots.is_empty() { continue; }
                emitter.code.local_get(tag_local);
                emitter.code.i64_const(v.tag);
                emitter.code.op(0x51);
                emitter.code.if_void();
                for (_, slot) in dec_slots {
                    emit_keep_type_decimals(emitter, &slot.ty, &loc.add_offset(slot.offset))?;
                }
                emitter.code.end();
            }
        }
        AggKind::Array(elem, len) => {
            let stride = emitter.env.elem_stride(elem)?;
            for idx in 0..*len {
                emit_keep_type_decimals(emitter, elem, &loc.add_offset(idx * stride))?;
            }
        }
    }
    Ok(())
}

pub fn emit_dec_frame_release(
    emitter: &mut WasmEmitter<'_>,
    keep_ret_local: Option<u32>,
) -> Result<(), WasmError> {
    let Some(mark) = emitter.dec_mark else { return Ok(()); };
    if let RetShape::Sret(kind) = emitter.ret_shape.clone()
        && let Some(sret_idx) = emitter.sret_local
    {
        emit_keep_agg_decimals(emitter, &kind, &MemLoc::PtrLocal { idx: sret_idx, offset: 0 })?;
    }
    for (param_idx, ty) in emitter.edit_dec_params.clone() {
        emit_keep_type_decimals(emitter, &ty, &MemLoc::PtrLocal { idx: param_idx, offset: 0 })?;
    }
    emitter.code.local_get(mark);
    if emitter.ret_shape == RetShape::Scalar(WasmScalar::Decimal)
        && let Some(ret_idx) = keep_ret_local
    {
        emitter.code.local_get(ret_idx);
    } else {
        emitter.code.i64_const(-1);
    }
    emitter.call_rt("sal_rt_dec_release_from");
    emitter.code.drop_();
    Ok(())
}
