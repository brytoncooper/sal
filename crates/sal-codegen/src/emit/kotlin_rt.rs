use super::kotlin_call::kt_copy_if_record;
use super::kotlin_expr::emit_kt_expr;
use super::{KtFnCtx, kt_type};
use crate::emit::contracts::LoweredContracts;
use crate::emit::{EmitContext, EmitError, module_uses_decimal};
use sal_core::ast::{ContractClause, Expr, Item, Stmt, TypeExpr};
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub fn emit_kt_ensures_checks(
    out: &mut String,
    ensures: &[Expr],
    indent: usize,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let bool_ty = TypeExpr::named("Bool");
    for ens in ensures {
        let cond = emit_kt_expr(ens, Some(&bool_ty), ctx, locals)?;
        let _ = writeln!(
            out,
            "{pad}if (!({cond})) throw IllegalStateException(\"SAL contract violation\")"
        );
    }
    Ok(())
}

pub fn emit_kt_entry_contracts(
    out: &mut String,
    lc: &LoweredContracts,
    fc: &mut KtFnCtx<'_>,
) -> Result<(), EmitError> {
    let bool_ty = TypeExpr::named("Bool");
    for req in &lc.requires {
        let cond = emit_kt_expr(req, Some(&bool_ty), fc.ctx, &fc.locals)?;
        let _ = writeln!(
            out,
            "    if (!({cond})) throw IllegalStateException(\"SAL contract violation\")"
        );
    }
    for (old_name, old_expr) in &lc.old_bindings {
        let old_ty = fc.ctx.infer_expr_type(old_expr, &fc.locals);
        let raw = emit_kt_expr(old_expr, old_ty.as_ref(), fc.ctx, &fc.locals)?;
        if let Some(ty) = old_ty {
            let kty = kt_type(&ty, fc.ctx)?;
            let val = if fc.ctx.is_record_type(&ty) {
                format!("({raw}).deepCopy()")
            } else {
                raw
            };
            let _ = writeln!(out, "    val {old_name}: {kty} = {val}");
            fc.locals.insert(old_name.clone(), ty);
        } else {
            let _ = writeln!(out, "    val {old_name} = {raw}");
        }
    }
    Ok(())
}

pub fn emit_kt_return(
    out: &mut String,
    value: Option<&Expr>,
    indent: usize,
    fc: &KtFnCtx<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let is_unit = matches!(fc.ctx.resolve_base(fc.fn_ret), TypeExpr::Named(n) if n == "Unit");
    match value {
        Some(e) => {
            let raw = emit_kt_expr(e, Some(fc.fn_ret), fc.ctx, &fc.locals)?;
            let v = kt_copy_if_record(e, fc.fn_ret, raw, fc.ctx);
            if is_unit {
                if v != "Unit" {
                    let _ = writeln!(out, "{pad}{v}");
                }
                if !fc.ensures.is_empty() {
                    emit_kt_ensures_checks(out, fc.ensures, indent, fc.ctx, &fc.locals)?;
                }
                let _ = writeln!(out, "{pad}return");
            } else if fc.ensures.is_empty() {
                let _ = writeln!(out, "{pad}return {v}");
            } else {
                let kty = kt_type(fc.fn_ret, fc.ctx)?;
                let res_name = fc.result_name;
                let mut ens_locals = fc.locals.clone();
                ens_locals.insert(res_name.to_string(), fc.fn_ret.clone());
                let _ = writeln!(out, "{pad}return run {{");
                let _ = writeln!(out, "{pad}    val {res_name}: {kty} = {v}");
                emit_kt_ensures_checks(out, fc.ensures, indent + 4, fc.ctx, &ens_locals)?;
                let _ = writeln!(out, "{pad}    {res_name}");
                let _ = writeln!(out, "{pad}}}");
            }
        }
        None => {
            if !fc.ensures.is_empty() {
                emit_kt_ensures_checks(out, fc.ensures, indent, fc.ctx, &fc.locals)?;
            }
            let _ = writeln!(out, "{pad}return");
        }
    }
    Ok(())
}

pub fn kt_module_needs_dec(items: &[&Item], ctx: &EmitContext) -> bool {
    if module_uses_decimal(items, ctx) {
        return true;
    }
    let mut stmt_stack: Vec<&Stmt> = Vec::new();
    let mut expr_stack: Vec<&Expr> = Vec::new();
    for &item in items {
        if let Item::Fn(f) = item {
            stmt_stack.extend(f.body.iter());
            for clause in &f.contracts {
                match clause {
                    ContractClause::Requires(e, _) | ContractClause::Ensures(e, _) => {
                        expr_stack.push(e);
                    }
                }
            }
        }
    }
    while let Some(stmt) = stmt_stack.pop() {
        match stmt {
            Stmt::Let { ty, value, .. } => {
                if ty.as_ref().is_some_and(|t| matches!(ctx.resolve_base(t), TypeExpr::Named(n) if n == "Decimal")) {
                    return true;
                }
                expr_stack.push(value);
            }
            Stmt::Assign { target, value, .. } => {
                expr_stack.push(target);
                expr_stack.push(value);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                expr_stack.push(cond);
                stmt_stack.extend(then_body.iter());
                stmt_stack.extend(else_body.iter());
            }
            Stmt::While { cond, body, .. } => {
                expr_stack.push(cond);
                stmt_stack.extend(body.iter());
            }
            Stmt::ForRange { start, end, body, .. } => {
                expr_stack.push(start);
                expr_stack.push(end);
                stmt_stack.extend(body.iter());
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
            Stmt::Match { scrutinee, arms, .. } => {
                expr_stack.push(scrutinee);
                for arm in arms {
                    stmt_stack.extend(arm.body.iter());
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    expr_stack.push(v);
                }
            }
            Stmt::Expr { expr, .. } => expr_stack.push(expr),
        }
    }
    while let Some(expr) = expr_stack.pop() {
        match expr {
            Expr::UnitWrap { unit, expr, .. } => {
                if ctx.units.get(unit).is_some_and(|b| matches!(ctx.resolve_base(b), TypeExpr::Named(n) if n == "Decimal")) {
                    return true;
                }
                expr_stack.push(expr);
            }
            Expr::Cast { expr, ty, .. } => {
                if matches!(ctx.resolve_base(ty), TypeExpr::Named(n) if n == "Decimal") {
                    return true;
                }
                expr_stack.push(expr);
            }
            Expr::Unary { expr, .. }
            | Expr::FieldAccess { base: expr, .. }
            | Expr::Old { expr, .. } => {
                expr_stack.push(expr);
            }
            Expr::Binary { lhs, rhs, .. } => {
                expr_stack.push(lhs);
                expr_stack.push(rhs);
            }
            Expr::Call { callee, args, .. } => {
                if callee.starts_with("decimal") {
                    return true;
                }
                for a in args {
                    expr_stack.push(&a.expr);
                }
            }
            _ => {}
        }
    }
    false
}

pub fn emit_kt_arith_rt(out: &mut String) {
    out.push_str(
        "private fun salCheckSigned(v: Long, min: Long, max: Long): Long {\n\
         \x20   if (v < min || v > max) throw ArithmeticException(\"SAL integer overflow\")\n\
         \x20   return v\n\
         }\n\
         private fun salCheckUnsigned(v: Long, max: Long): Long {\n\
         \x20   if (v < 0L || v > max) throw ArithmeticException(\"SAL unsigned integer overflow\")\n\
         \x20   return v\n\
         }\n\
         private fun salAddI64(a: Long, b: Long): Long = Math.addExact(a, b)\n\
         private fun salSubI64(a: Long, b: Long): Long = Math.subtractExact(a, b)\n\
         private fun salMulI64(a: Long, b: Long): Long = Math.multiplyExact(a, b)\n\
         private fun salDivI64(a: Long, b: Long): Long {\n\
         \x20   if (b == 0L || (a == Long.MIN_VALUE && b == -1L)) throw ArithmeticException(\"SAL I64 div overflow/zero\")\n\
         \x20   return a / b\n\
         }\n\
         private fun salRemI64(a: Long, b: Long): Long {\n\
         \x20   if (b == 0L || (a == Long.MIN_VALUE && b == -1L)) throw ArithmeticException(\"SAL I64 rem overflow/zero\")\n\
         \x20   return a % b\n\
         }\n\
         private fun salNegI64(a: Long): Long = Math.negateExact(a)\n\
         private fun salAddI32(a: Int, b: Int): Int = Math.addExact(a, b)\n\
         private fun salSubI32(a: Int, b: Int): Int = Math.subtractExact(a, b)\n\
         private fun salMulI32(a: Int, b: Int): Int = Math.multiplyExact(a, b)\n\
         private fun salDivI32(a: Int, b: Int): Int {\n\
         \x20   if (b == 0 || (a == Int.MIN_VALUE && b == -1)) throw ArithmeticException(\"SAL I32 div overflow/zero\")\n\
         \x20   return a / b\n\
         }\n\
         private fun salRemI32(a: Int, b: Int): Int {\n\
         \x20   if (b == 0 || (a == Int.MIN_VALUE && b == -1)) throw ArithmeticException(\"SAL I32 rem overflow/zero\")\n\
         \x20   return a % b\n\
         }\n\
         private fun salNegI32(a: Int): Int = Math.negateExact(a)\n\
         private fun salAddI16(a: Short, b: Short): Short = salCheckSigned(a.toLong() + b.toLong(), -32768L, 32767L).toShort()\n\
         private fun salSubI16(a: Short, b: Short): Short = salCheckSigned(a.toLong() - b.toLong(), -32768L, 32767L).toShort()\n\
         private fun salMulI16(a: Short, b: Short): Short = salCheckSigned(a.toLong() * b.toLong(), -32768L, 32767L).toShort()\n\
         private fun salDivI16(a: Short, b: Short): Short {\n\
         \x20   if (b.toInt() == 0 || (a == Short.MIN_VALUE && b.toInt() == -1)) throw ArithmeticException(\"SAL I16 div overflow/zero\")\n\
         \x20   return (a.toInt() / b.toInt()).toShort()\n\
         }\n\
         private fun salRemI16(a: Short, b: Short): Short {\n\
         \x20   if (b.toInt() == 0 || (a == Short.MIN_VALUE && b.toInt() == -1)) throw ArithmeticException(\"SAL I16 rem overflow/zero\")\n\
         \x20   return (a.toInt() % b.toInt()).toShort()\n\
         }\n\
         private fun salNegI16(a: Short): Short = salCheckSigned(-a.toLong(), -32768L, 32767L).toShort()\n\
         private fun salAddI8(a: Byte, b: Byte): Byte = salCheckSigned(a.toLong() + b.toLong(), -128L, 127L).toByte()\n\
         private fun salSubI8(a: Byte, b: Byte): Byte = salCheckSigned(a.toLong() - b.toLong(), -128L, 127L).toByte()\n\
         private fun salMulI8(a: Byte, b: Byte): Byte = salCheckSigned(a.toLong() * b.toLong(), -128L, 127L).toByte()\n\
         private fun salDivI8(a: Byte, b: Byte): Byte {\n\
         \x20   if (b.toInt() == 0 || (a == Byte.MIN_VALUE && b.toInt() == -1)) throw ArithmeticException(\"SAL I8 div overflow/zero\")\n\
         \x20   return (a.toInt() / b.toInt()).toByte()\n\
         }\n\
         private fun salRemI8(a: Byte, b: Byte): Byte {\n\
         \x20   if (b.toInt() == 0 || (a == Byte.MIN_VALUE && b.toInt() == -1)) throw ArithmeticException(\"SAL I8 rem overflow/zero\")\n\
         \x20   return (a.toInt() % b.toInt()).toByte()\n\
         }\n\
         private fun salNegI8(a: Byte): Byte = salCheckSigned(-a.toLong(), -128L, 127L).toByte()\n\
         private fun salAddU8(a: UByte, b: UByte): UByte = salCheckUnsigned(a.toLong() + b.toLong(), 255L).toUByte()\n\
         private fun salSubU8(a: UByte, b: UByte): UByte = salCheckUnsigned(a.toLong() - b.toLong(), 255L).toUByte()\n\
         private fun salMulU8(a: UByte, b: UByte): UByte = salCheckUnsigned(a.toLong() * b.toLong(), 255L).toUByte()\n\
         private fun salDivU8(a: UByte, b: UByte): UByte { if (b == 0u.toUByte()) throw ArithmeticException(\"SAL U8 div0\"); return (a / b).toUByte() }\n\
         private fun salRemU8(a: UByte, b: UByte): UByte { if (b == 0u.toUByte()) throw ArithmeticException(\"SAL U8 rem0\"); return (a % b).toUByte() }\n\
         private fun salAddU16(a: UShort, b: UShort): UShort = salCheckUnsigned(a.toLong() + b.toLong(), 65535L).toUShort()\n\
         private fun salSubU16(a: UShort, b: UShort): UShort = salCheckUnsigned(a.toLong() - b.toLong(), 65535L).toUShort()\n\
         private fun salMulU16(a: UShort, b: UShort): UShort = salCheckUnsigned(a.toLong() * b.toLong(), 65535L).toUShort()\n\
         private fun salDivU16(a: UShort, b: UShort): UShort { if (b == 0u.toUShort()) throw ArithmeticException(\"SAL U16 div0\"); return (a / b).toUShort() }\n\
         private fun salRemU16(a: UShort, b: UShort): UShort { if (b == 0u.toUShort()) throw ArithmeticException(\"SAL U16 rem0\"); return (a % b).toUShort() }\n\
         private fun salAddU32(a: UInt, b: UInt): UInt = salCheckUnsigned(a.toLong() + b.toLong(), 4294967295L).toUInt()\n\
         private fun salSubU32(a: UInt, b: UInt): UInt = salCheckUnsigned(a.toLong() - b.toLong(), 4294967295L).toUInt()\n\
         private fun salMulU32(a: UInt, b: UInt): UInt {\n\
         \x20   val p = a.toULong() * b.toULong()\n\
         \x20   if (p > 4294967295uL) throw ArithmeticException(\"SAL U32 mul overflow\")\n\
         \x20   return p.toUInt()\n\
         }\n\
         private fun salDivU32(a: UInt, b: UInt): UInt { if (b == 0u) throw ArithmeticException(\"SAL U32 div0\"); return a / b }\n\
         private fun salRemU32(a: UInt, b: UInt): UInt { if (b == 0u) throw ArithmeticException(\"SAL U32 rem0\"); return a % b }\n\
         private fun salAddU64(a: ULong, b: ULong): ULong { val r = a + b; if (r < a) throw ArithmeticException(\"SAL U64 add overflow\"); return r }\n\
         private fun salSubU64(a: ULong, b: ULong): ULong { if (a < b) throw ArithmeticException(\"SAL U64 underflow\"); return a - b }\n\
         private fun salMulU64(a: ULong, b: ULong): ULong { if (b != 0uL && a > ULong.MAX_VALUE / b) throw ArithmeticException(\"SAL U64 mul overflow\"); return a * b }\n\
         private fun salDivU64(a: ULong, b: ULong): ULong { if (b == 0uL) throw ArithmeticException(\"SAL U64 div0\"); return a / b }\n\
         private fun salRemU64(a: ULong, b: ULong): ULong { if (b == 0uL) throw ArithmeticException(\"SAL U64 rem0\"); return a % b }\n\
         private fun salSignedToU64(v: Long): ULong { if (v < 0L) throw ArithmeticException(\"SAL cast out of range\"); return v.toULong() }\n\
         private fun salU64ToSigned(v: ULong, max: Long): Long { if (v > max.toULong()) throw ArithmeticException(\"SAL cast out of range\"); return v.toLong() }\n\
         private fun salU64ToUnsigned(v: ULong, max: ULong): ULong { if (v > max) throw ArithmeticException(\"SAL cast out of range\"); return v }\n\
         private fun salFloatToSigned(v: Double, lo: Double, loInc: Boolean, hi: Double): Long {\n\
         \x20   if (v.isNaN() || v.isInfinite() || !(if (loInc) v >= lo else v > lo) || !(v < hi)) throw ArithmeticException(\"SAL float cast out of range\")\n\
         \x20   return v.toLong()\n\
         }\n\
         private fun salFloatToU64(v: Double): ULong {\n\
         \x20   if (v.isNaN() || v.isInfinite() || !(v > -1.0) || !(v < 18446744073709551616.0)) throw ArithmeticException(\"SAL float cast out of range\")\n\
         \x20   if (v < 0.0) return 0uL\n\
         \x20   return if (v < 9223372036854775808.0) v.toLong().toULong() else (v - 9223372036854775808.0).toLong().toULong() + 9223372036854775808uL\n\
         }\n\n",
    );
    out.push_str(super::kotlin_p111::KT_P111_RT);
}

pub fn emit_kt_decimal_rt(out: &mut String) {
    out.push_str(
        "private val SAL_DEC_MAX_COEFF = BigInteger(\"9999999999999999999999999999999999\")\n\
         private val SAL_U64_MAX_BI = BigInteger(\"18446744073709551615\")\n\
         private fun salCheckDec(v: BigDecimal): BigDecimal {\n\
         \x20   if (v.compareTo(BigDecimal.ZERO) == 0) return BigDecimal.ZERO\n\
         \x20   val n = v.stripTrailingZeros()\n\
         \x20   val norm = if (n.scale() < 0) n.setScale(0) else n\n\
         \x20   if (norm.scale() > 28) throw ArithmeticException(\"SAL Decimal scale overflow\")\n\
         \x20   if (norm.unscaledValue().abs() > SAL_DEC_MAX_COEFF) throw ArithmeticException(\"SAL Decimal overflow\")\n\
         \x20   return norm\n\
         }\n\
         private fun salDecLit(s: String): BigDecimal = salCheckDec(BigDecimal(s))\n\
         private fun salDecAdd(a: BigDecimal, b: BigDecimal): BigDecimal = salCheckDec(a.add(b))\n\
         private fun salDecSub(a: BigDecimal, b: BigDecimal): BigDecimal = salCheckDec(a.subtract(b))\n\
         private fun salDecMul(a: BigDecimal, b: BigDecimal): BigDecimal = salCheckDec(a.multiply(b))\n\
         private fun salDecNeg(a: BigDecimal): BigDecimal = salCheckDec(a.negate())\n\
         private fun salDecFromScaled(m: Long, s: Long): BigDecimal {\n\
         \x20   if (s < 0L || s > 28L) throw ArithmeticException(\"SAL Decimal scale out of range\")\n\
         \x20   return salCheckDec(BigDecimal.valueOf(m, s.toInt()))\n\
         }\n\
         private fun salDecMantissa(v: BigDecimal): Long = salCheckDec(v).unscaledValue().longValueExact()\n\
         private fun salDecScale(v: BigDecimal): Long = salCheckDec(v).scale().toLong()\n\
         private fun salDecToSigned(v: BigDecimal, min: Long, max: Long): Long {\n\
         \x20   val bi = salCheckDec(v).setScale(0, RoundingMode.DOWN).toBigInteger()\n\
         \x20   if (bi < BigInteger.valueOf(min) || bi > BigInteger.valueOf(max)) throw ArithmeticException(\"SAL Decimal cast out of range\")\n\
         \x20   return bi.longValueExact()\n\
         }\n\
         private fun salDecToU64(v: BigDecimal): ULong {\n\
         \x20   val bi = salCheckDec(v).setScale(0, RoundingMode.DOWN).toBigInteger()\n\
         \x20   if (bi < BigInteger.ZERO || bi > SAL_U64_MAX_BI) throw ArithmeticException(\"SAL Decimal cast out of range\")\n\
         \x20   return bi.toString().toULong()\n\
         }\n\
         private fun salFloatToDec(v: Double): BigDecimal {\n\
         \x20   if (v.isNaN() || v.isInfinite()) throw ArithmeticException(\"SAL non-finite float to Decimal\")\n\
         \x20   return salCheckDec(BigDecimal.valueOf(v))\n\
         }\n\n",
    );
}
