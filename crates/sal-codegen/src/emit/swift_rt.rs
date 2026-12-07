use super::swift_expr::swift_is_decimal;
use crate::emit::EmitContext;
use sal_core::ast::{Expr, Stmt};

pub fn swift_expr_uses_dec(expr: &Expr, ctx: &EmitContext) -> bool {
    match expr {
        Expr::UnitWrap { unit, expr, .. } => {
            ctx.units.get(unit).is_some_and(|b| swift_is_decimal(b, ctx))
                || swift_expr_uses_dec(expr, ctx)
        }
        Expr::Cast { expr, ty, .. } => {
            swift_is_decimal(ty, ctx) || swift_expr_uses_dec(expr, ctx)
        }
        Expr::Unary { expr, .. } | Expr::FieldAccess { base: expr, .. } => {
            swift_expr_uses_dec(expr, ctx)
        }
        Expr::Binary { lhs, rhs, .. } => {
            swift_expr_uses_dec(lhs, ctx) || swift_expr_uses_dec(rhs, ctx)
        }
        Expr::Call { callee, args, .. } => {
            callee.starts_with("decimal") || args.iter().any(|a| swift_expr_uses_dec(&a.expr, ctx))
        }
        _ => false,
    }
}

pub fn swift_stmts_use_dec(stmts: &[Stmt], ctx: &EmitContext) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { ty, value, .. } => {
            ty.as_ref().is_some_and(|t| swift_is_decimal(t, ctx))
                || swift_expr_uses_dec(value, ctx)
        }
        Stmt::Assign { target, value, .. } => {
            swift_expr_uses_dec(target, ctx) || swift_expr_uses_dec(value, ctx)
        }
        Stmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            swift_expr_uses_dec(cond, ctx)
                || swift_stmts_use_dec(then_body, ctx)
                || swift_stmts_use_dec(else_body, ctx)
        }
        Stmt::While { cond, body, .. } => {
            swift_expr_uses_dec(cond, ctx) || swift_stmts_use_dec(body, ctx)
        }
        Stmt::Match { scrutinee, arms, .. } => {
            swift_expr_uses_dec(scrutinee, ctx)
                || arms.iter().any(|a| swift_stmts_use_dec(&a.body, ctx))
        }
        Stmt::Return { value, .. } => value.as_ref().is_some_and(|e| swift_expr_uses_dec(e, ctx)),
        Stmt::Expr { expr, .. } => swift_expr_uses_dec(expr, ctx),
    })
}

pub fn emit_swift_int_rt(out: &mut String) {
    out.push_str(
        "private func salDiv<T: FixedWidthInteger>(_ a: T, _ b: T) -> T {\n\
         \x20   let r = a.dividedReportingOverflow(by: b)\n\
         \x20   if r.overflow { preconditionFailure(\"SAL integer division overflow or division by zero\") }\n\
         \x20   return r.partialValue\n\
         }\n\
         private func salRem<T: FixedWidthInteger>(_ a: T, _ b: T) -> T {\n\
         \x20   let r = a.remainderReportingOverflow(dividingBy: b)\n\
         \x20   if r.overflow { preconditionFailure(\"SAL integer remainder overflow or division by zero\") }\n\
         \x20   return r.partialValue\n\
         }\n\n",
    );
}

pub fn emit_swift_decimal_rt(out: &mut String) {
    out.push_str(
        "private func salCheckDec(_ input: Decimal) -> Decimal {\n\
         \x20   var v = input\n\
         \x20   if v.isNaN || !v.isFinite { preconditionFailure(\"SAL Decimal overflow\") }\n\
         \x20   if v.isZero { return Decimal(0) }\n\
         \x20   NSDecimalCompact(&v)\n\
         \x20   let scale = v.exponent < 0 ? -v.exponent : 0\n\
         \x20   if scale > 28 { preconditionFailure(\"SAL Decimal scale overflow\") }\n\
         \x20   let mag = v < 0 ? -v : v\n\
         \x20   let scaled = mag * Decimal(sign: .plus, exponent: scale, significand: 1)\n\
         \x20   let maxCoeff = Decimal(string: \"9999999999999999999999999999999999\")!\n\
         \x20   if scaled.isNaN || scaled > maxCoeff { preconditionFailure(\"SAL Decimal overflow\") }\n\
         \x20   return v\n\
         }\n\
         private func salDecLit(_ s: String) -> Decimal {\n\
         \x20   guard let d = Decimal(string: s) else { preconditionFailure(\"invalid SAL Decimal literal\") }\n\
         \x20   return salCheckDec(d)\n\
         }\n\
         private func salDecAdd(_ a: Decimal, _ b: Decimal) -> Decimal {\n\
         \x20   var x = a; var y = b; var out = Decimal()\n\
         \x20   if NSDecimalAdd(&out, &x, &y, .plain) != .noError { preconditionFailure(\"SAL Decimal add overflow\") }\n\
         \x20   return salCheckDec(out)\n\
         }\n\
         private func salDecSub(_ a: Decimal, _ b: Decimal) -> Decimal {\n\
         \x20   var x = a; var y = b; var out = Decimal()\n\
         \x20   if NSDecimalSubtract(&out, &x, &y, .plain) != .noError { preconditionFailure(\"SAL Decimal sub overflow\") }\n\
         \x20   return salCheckDec(out)\n\
         }\n\
         private func salDecMul(_ a: Decimal, _ b: Decimal) -> Decimal {\n\
         \x20   var x = a; var y = b; var out = Decimal()\n\
         \x20   if NSDecimalMultiply(&out, &x, &y, .plain) != .noError { preconditionFailure(\"SAL Decimal mul overflow\") }\n\
         \x20   return salCheckDec(out)\n\
         }\n\
         private func salDecFromScaled(_ m: Int64, _ s: Int64) -> Decimal {\n\
         \x20   if s < 0 || s > 28 { preconditionFailure(\"SAL Decimal scale out of range\") }\n\
         \x20   let d = Decimal(sign: m < 0 ? .minus : .plus, exponent: -Int(s), significand: Decimal(m.magnitude))\n\
         \x20   return salCheckDec(d)\n\
         }\n\
         private func salDecScale(_ input: Decimal) -> Int64 {\n\
         \x20   let v = salCheckDec(input)\n\
         \x20   if v.isZero { return 0 }\n\
         \x20   return Int64(v.exponent < 0 ? -v.exponent : 0)\n\
         }\n\
         private func salDecMantissa(_ input: Decimal) -> Int64 {\n\
         \x20   let v = salCheckDec(input)\n\
         \x20   if v.isZero { return 0 }\n\
         \x20   let s = v.exponent < 0 ? -v.exponent : 0\n\
         \x20   let scaled = v * Decimal(sign: .plus, exponent: s, significand: 1)\n\
         \x20   guard let res = Int64(scaled.description) else { preconditionFailure(\"SAL Decimal mantissa out of Int64\") }\n\
         \x20   return res\n\
         }\n\
         private func salDecToInt<T: FixedWidthInteger>(_ input: Decimal, _ ty: T.Type) -> T {\n\
         \x20   var src = salCheckDec(input); var out = Decimal()\n\
         \x20   NSDecimalRound(&out, &src, 0, src < 0 ? .up : .down)\n\
         \x20   guard let res = T(out.description) else { preconditionFailure(\"SAL Decimal cast out of range\") }\n\
         \x20   return res\n\
         }\n\
         private func salFloatToDec(_ v: Double) -> Decimal {\n\
         \x20   guard v.isFinite else { preconditionFailure(\"SAL non-finite float to Decimal\") }\n\
         \x20   return salCheckDec(Decimal(v))\n\
         }\n\n",
    );
}
