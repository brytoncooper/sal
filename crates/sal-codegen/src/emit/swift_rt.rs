use super::swift_expr::emit_swift_expr;
use super::{SwiftFnCtx, swift_type};
use crate::emit::contracts::LoweredContracts;
use crate::emit::{EmitContext, EmitError};
use sal_core::ast::{ContractClause, Expr, FnDecl, Stmt, TypeExpr};
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub fn swift_ident(name: &str) -> String {
    match name {
        "as" | "associatedtype" | "break" | "case" | "catch" | "class" | "continue"
        | "default" | "defer" | "deinit" | "do" | "else" | "enum" | "extension" | "fallthrough"
        | "false" | "fileprivate" | "for" | "func" | "guard" | "if" | "import" | "in" | "init"
        | "inout" | "internal" | "is" | "let" | "nil" | "open" | "operator" | "precedencegroup"
        | "private" | "protocol" | "public" | "repeat" | "rethrows" | "return" | "self"
        | "Self" | "static" | "struct" | "subscript" | "super" | "switch" | "throw" | "throws"
        | "true" | "try" | "typealias" | "var" | "where" | "while" => format!("`{name}`"),
        _ => name.to_string(),
    }
}

pub fn swift_expr_uses_dec(expr: &Expr, ctx: &EmitContext) -> bool {
    match expr {
        Expr::UnitWrap { unit, expr, .. } => {
            ctx.units.get(unit).is_some_and(|b| ctx.is_decimal(b))
                || swift_expr_uses_dec(expr, ctx)
        }
        Expr::Cast { expr, ty, .. } => {
            ctx.is_decimal(ty) || swift_expr_uses_dec(expr, ctx)
        }
        Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. }
        | Expr::Old { expr, .. } => swift_expr_uses_dec(expr, ctx),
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
            ty.as_ref().is_some_and(|t| ctx.is_decimal(t))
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
        Stmt::ForRange { start, end, body, .. } => {
            swift_expr_uses_dec(start, ctx)
                || swift_expr_uses_dec(end, ctx)
                || swift_stmts_use_dec(body, ctx)
        }
        Stmt::Break(_) | Stmt::Continue(_) => false,
        Stmt::Match { scrutinee, arms, .. } => {
            swift_expr_uses_dec(scrutinee, ctx)
                || arms.iter().any(|a| swift_stmts_use_dec(&a.body, ctx))
        }
        Stmt::Return { value, .. } => value.as_ref().is_some_and(|e| swift_expr_uses_dec(e, ctx)),
        Stmt::Expr { expr, .. } => swift_expr_uses_dec(expr, ctx),
    })
}

pub fn swift_fn_uses_dec(f: &FnDecl, ctx: &EmitContext) -> bool {
    swift_stmts_use_dec(&f.body, ctx)
        || f.contracts.iter().any(|c| match c {
            ContractClause::Requires(e, _) | ContractClause::Ensures(e, _) => {
                swift_expr_uses_dec(e, ctx)
            }
        })
}

pub fn emit_swift_ensures_checks(
    out: &mut String,
    ensures: &[Expr],
    indent: usize,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let bool_ty = TypeExpr::named("Bool");
    for ens in ensures {
        let cond = emit_swift_expr(ens, Some(&bool_ty), ctx, locals)?;
        let _ = writeln!(out, "{pad}if !({cond}) {{ fatalError(\"SAL contract violation\") }}");
    }
    Ok(())
}

pub fn emit_swift_entry_contracts(
    out: &mut String,
    lc: &LoweredContracts,
    fc: &mut SwiftFnCtx<'_>,
) -> Result<(), EmitError> {
    let bool_ty = TypeExpr::named("Bool");
    for req in &lc.requires {
        let cond = emit_swift_expr(req, Some(&bool_ty), fc.ctx, &fc.locals)?;
        let _ = writeln!(out, "    if !({cond}) {{ fatalError(\"SAL contract violation\") }}");
    }
    for (old_name, old_expr) in &lc.old_bindings {
        let old_ty = fc.ctx.infer_expr_type(old_expr, &fc.locals);
        let val = emit_swift_expr(old_expr, old_ty.as_ref(), fc.ctx, &fc.locals)?;
        if let Some(ty) = old_ty {
            let sw_ty = swift_type(&ty, fc.ctx)?;
            let _ = writeln!(out, "    let {old_name}: {sw_ty} = {val}");
            fc.locals.insert(old_name.clone(), ty);
        } else {
            let _ = writeln!(out, "    let {old_name} = {val}");
        }
    }
    Ok(())
}

pub fn emit_swift_return(
    out: &mut String,
    value: Option<&Expr>,
    indent: usize,
    fc: &SwiftFnCtx<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let is_unit = matches!(fc.ctx.resolve_base(fc.fn_ret), TypeExpr::Named(n) if n == "Unit");
    match value {
        Some(e) => {
            let v = emit_swift_expr(e, Some(fc.fn_ret), fc.ctx, &fc.locals)?;
            if is_unit {
                if v != "()" {
                    let _ = writeln!(out, "{pad}{v}");
                }
                if !fc.ensures.is_empty() {
                    emit_swift_ensures_checks(out, fc.ensures, indent, fc.ctx, &fc.locals)?;
                }
                let _ = writeln!(out, "{pad}return");
            } else if fc.ensures.is_empty() {
                let _ = writeln!(out, "{pad}return {v}");
            } else {
                let sw_ty = swift_type(fc.fn_ret, fc.ctx)?;
                let res_name = fc.result_name;
                let mut ens_locals = fc.locals.clone();
                ens_locals.insert(res_name.to_string(), fc.fn_ret.clone());
                let _ = writeln!(out, "{pad}do {{");
                let _ = writeln!(out, "{pad}    let {res_name}: {sw_ty} = {v}");
                emit_swift_ensures_checks(out, fc.ensures, indent + 4, fc.ctx, &ens_locals)?;
                let _ = writeln!(out, "{pad}    return {res_name}");
                let _ = writeln!(out, "{pad}}}");
            }
        }
        None => {
            if !fc.ensures.is_empty() {
                emit_swift_ensures_checks(out, fc.ensures, indent, fc.ctx, &fc.locals)?;
            }
            let _ = writeln!(out, "{pad}return");
        }
    }
    Ok(())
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
    out.push_str(super::swift_p111::SWIFT_P111_RT);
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
