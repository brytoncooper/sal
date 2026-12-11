use super::rust_ops::{emit_rs_call, emit_rs_cast, rs_decimal_lit, rs_ident, rs_int_lit_typed};
use super::rust_runtime::{RsUses, rs_int_info};
use super::super::contracts::LoweredContracts;
use super::super::{EmitContext, EmitError, format_f32_lit, unsupported};
use sal_core::ast::{BinOp, Expr, TypeExpr, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub const TARGET: &str = "rust";

pub struct RsFnState<'a> {
    pub scalar_muts: BTreeSet<&'a str>,
    pub ref_records: BTreeSet<&'a str>,
    pub locals: BTreeMap<String, TypeExpr>,
    pub ret_ty: &'a TypeExpr,
    pub ensures: &'a [Expr],
    pub result_name: &'a str,
}

// @sace-calls view_type
pub fn rs_type(ty: &TypeExpr, ctx: &EmitContext, uses: &mut RsUses) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Int64" => Ok("i64".to_string()),
            "Int32" => Ok("i32".to_string()),
            "Int16" => Ok("i16".to_string()),
            "Int8" => Ok("i8".to_string()),
            "UInt64" => Ok("u64".to_string()),
            "UInt32" => Ok("u32".to_string()),
            "UInt16" => Ok("u16".to_string()),
            "UInt8" => Ok("u8".to_string()),
            "Float" | "Float64" => Ok("f64".to_string()),
            "Float32" => Ok("f32".to_string()),
            "Bytes" => Ok("Vec<u8>".to_string()),
            "Bool" => Ok("bool".to_string()),
            "Unit" => Ok("()".to_string()),
            "String" => Ok("String".to_string()),
            "Decimal" => {
                uses.uses_decimal = true;
                Ok("SalDecimal".to_string())
            }
            other if ctx.records.contains_key(other) || ctx.choices.contains_key(other) => {
                Ok(rs_ident(other))
            }
            other => Err(unsupported(TARGET, format!("type `{other}`"))),
        },
        TypeExpr::Generic { name, args } => match (name.as_str(), args.as_slice()) {
            ("Slice", [elem]) => Ok(super::super::p112_views::view_type(TARGET, &rs_type(elem, ctx, uses)?)),
            _ => Err(unsupported(TARGET, format!("generic type `{name}`"))),
        },
        TypeExpr::Array { elem, size } => {
            if *size == 0 {
                return Err(unsupported(TARGET, "zero-length Array"));
            }
            Ok(format!("[{}; {size}]", rs_type(elem, ctx, uses)?))
        }
    }
}

fn rs_needs_clone(ty: &TypeExpr, ctx: &EmitContext) -> bool {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => {
            n == "String"
                || n == "Bytes"
                || ctx.records.contains_key(n)
                || ctx.choices.contains_key(n)
        }
        TypeExpr::Array { elem, .. } => rs_needs_clone(elem, ctx),
        TypeExpr::Generic { .. } => false,
    }
}

pub fn emit_rs_contract_checks(
    out: &mut String,
    exprs: &[Expr],
    indent: usize,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let bt = TypeExpr::named("Bool");
    for expr in exprs {
        uses.uses_trap = true;
        let cond = emit_rs_expr(expr, Some(&bt), ctx, st, uses)?;
        let _ = writeln!(out, "{pad}if !({cond}) {{ sal_trap(\"SAL contract violation\"); }}");
    }
    Ok(())
}

pub fn emit_rs_entry_contracts(
    out: &mut String,
    lc: &LoweredContracts,
    ctx: &EmitContext,
    st: &mut RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<(), EmitError> {
    if !lc.requires.is_empty() {
        emit_rs_contract_checks(out, &lc.requires, 4, ctx, st, uses)?;
    }
    for (name, expr) in &lc.old_bindings {
        let ty = ctx
            .infer_expr_type(expr, &st.locals)
            .ok_or_else(|| unsupported(TARGET, format!("untyped old(...) snapshot `{name}`")))?;
        let _ = rs_type(&ty, ctx, uses)?;
        let rhs = emit_rs_expr(expr, Some(&ty), ctx, st, uses)?;
        let _ = writeln!(out, "    let {name} = {rhs};");
        st.scalar_muts.remove(name.as_str());
        st.ref_records.remove(name.as_str());
        st.locals.insert(name.clone(), ty);
    }
    Ok(())
}

pub fn emit_rs_return(
    out: &mut String,
    value: Option<&Expr>,
    indent: usize,
    ctx: &EmitContext,
    st: &mut RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    if matches!(ctx.resolve_base(st.ret_ty), TypeExpr::Named(n) if n == "Unit") {
        if let Some(e) = value
            && !matches!(e, Expr::Var(name, _) if name == "Unit")
        {
            let v = emit_rs_expr(e, Some(st.ret_ty), ctx, st, uses)?;
            let _ = writeln!(out, "{pad}{v};");
        }
        if !st.ensures.is_empty() {
            emit_rs_contract_checks(out, st.ensures, indent, ctx, st, uses)?;
        }
        let _ = writeln!(out, "{pad}return;");
        return Ok(());
    }
    if st.ensures.is_empty() {
        match value {
            Some(e) => {
                let _ = writeln!(out, "{pad}return {};", emit_rs_expr(e, Some(st.ret_ty), ctx, st, uses)?);
            }
            None => {
                let _ = writeln!(out, "{pad}return;");
            }
        }
        return Ok(());
    }
    match value {
        Some(e) => {
            let val = emit_rs_expr(e, Some(st.ret_ty), ctx, st, uses)?;
            let res_name = st.result_name;
            let _ = writeln!(out, "{pad}{{");
            let _ = writeln!(out, "{pad}    let {res_name} = {val};");
            let prev_local = st.locals.insert(res_name.to_string(), st.ret_ty.clone());
            let prev_mut = st.scalar_muts.remove(res_name);
            let prev_rec = st.ref_records.remove(res_name);
            let check_res = emit_rs_contract_checks(out, st.ensures, indent + 4, ctx, st, uses);
            if let Some(prev) = prev_local {
                st.locals.insert(res_name.to_string(), prev);
            } else {
                st.locals.remove(res_name);
            }
            if prev_mut {
                st.scalar_muts.insert(res_name);
            }
            if prev_rec {
                st.ref_records.insert(res_name);
            }
            check_res?;
            let _ = writeln!(out, "{pad}    return {res_name};");
            let _ = writeln!(out, "{pad}}}");
        }
        None => {
            emit_rs_contract_checks(out, st.ensures, indent, ctx, st, uses)?;
            let _ = writeln!(out, "{pad}return;");
        }
    }
    Ok(())
}

pub fn emit_rs_place(
    expr: &Expr,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    match expr {
        Expr::Var(v, _) => {
            let rv = rs_ident(v);
            if st.scalar_muts.contains(v.as_str()) {
                Ok(format!("(*{rv})"))
            } else {
                Ok(rv)
            }
        }
        Expr::FieldAccess { base, field, .. } => {
            Ok(format!("{}.{}", emit_rs_place(base, ctx, st, uses)?, rs_ident(field)))
        }
        _ => emit_rs_expr(expr, None, ctx, st, uses),
    }
}

fn emit_rs_binary(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    if matches!(op, BinOp::And | BinOp::Or) {
        let bt = TypeExpr::named("Bool");
        let l = emit_rs_expr(lhs, Some(&bt), ctx, st, uses)?;
        let r = emit_rs_expr(rhs, Some(&bt), ctx, st, uses)?;
        let op_s = if op == BinOp::And { "&&" } else { "||" };
        return Ok(format!("({l} {op_s} {r})"));
    }
    let is_arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
    let op_ty = ctx.binary_operand_type(op, lhs, rhs, expected, &st.locals);
    let l = emit_rs_expr(lhs, op_ty.as_ref(), ctx, st, uses)?;
    let r = emit_rs_expr(rhs, op_ty.as_ref(), ctx, st, uses)?;
    if op_ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) {
        uses.uses_decimal = true;
        return match op {
            BinOp::Add => Ok(format!("({l}).add({r})")),
            BinOp::Sub => Ok(format!("({l}).sub({r})")),
            BinOp::Mul => Ok(format!("({l}).mul({r})")),
            BinOp::Div | BinOp::Rem => Err(unsupported(TARGET, format!("Decimal `{op}`"))),
            _ => Ok(format!("({l} {op} {r})")),
        };
    }
    if is_arith
        && let Some(w) = op_ty.as_ref().and_then(|t| ctx.int_width(t))
    {
        uses.arith_widths.insert(w);
        let (rt, _) = rs_int_info(w);
        let tag = match op {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::Mul => "mul",
            BinOp::Div => "div",
            _ => "rem",
        };
        return Ok(format!("sal_{tag}_{rt}({l}, {r})"));
    }
    Ok(format!("({l} {op} {r})"))
}

// @sace-calls emit_rs_array_lit
// @sace-calls emit_rs_bit_not
// @sace-calls emit_rs_bitwise
pub fn emit_rs_expr(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &RsFnState<'_>,
    uses: &mut RsUses,
) -> Result<String, EmitError> {
    let exp_dec = expected.is_some_and(|t| ctx.is_decimal(t));
    let exp_w = expected.and_then(|t| ctx.int_width(t));
    match expr {
        Expr::IntLit(n, _) => {
            if exp_dec {
                return rs_decimal_lit(&n.to_string(), false, uses);
            }
            rs_int_lit_typed(*n, exp_w)
        }
        Expr::FloatLit(v, raw, _) => {
            if !v.is_finite() {
                return Err(unsupported(TARGET, "non-finite float literal"));
            }
            if exp_dec {
                return rs_decimal_lit(raw, false, uses);
            }
            if expected.is_some_and(|t| ctx.is_float32(t)) {
                Ok(format_f32_lit(raw, "_f32"))
            } else {
                Ok(raw.to_string())
            }
        }
        Expr::BoolLit(b, _) => Ok(b.to_string()),
        Expr::StrLit(s, _) => Ok(format!("{s:?}.to_string()")),
        Expr::Var(v, _) => {
            if !st.locals.contains_key(v) && let Some(choice) = ctx.variants.get(v) {
                return Ok(format!("{}::{}", rs_ident(choice), rs_ident(v)));
            }
            let rv = rs_ident(v);
            let clone_it = st.ref_records.contains(v.as_str())
                || st.locals.get(v).is_some_and(|t| rs_needs_clone(t, ctx));
            if st.scalar_muts.contains(v.as_str()) {
                return Ok(if clone_it { format!("(*{rv}).clone()") } else { format!("(*{rv})") });
            }
            Ok(if clone_it { format!("({rv}).clone()") } else { rv })
        }
        Expr::UnitWrap { expr, unit, .. } => {
            let base = ctx
                .units
                .get(unit)
                .ok_or_else(|| unsupported(TARGET, format!("unknown unit `{unit}`")))?;
            let _ = rs_type(base, ctx, uses)?;
            emit_rs_expr(expr, Some(base), ctx, st, uses)
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
        Expr::If { .. } | Expr::Match { .. } => Err(unsupported(TARGET, "if/match expressions")),
        Expr::ArrayLit { elements, .. } => super::rust_p111::emit_rs_array_lit(elements, expected, ctx, st, uses),
        Expr::Cast { expr, ty, .. } => emit_rs_cast(expr, ty, ctx, st, uses),
        Expr::Unary { op: UnaryOp::BitNot, expr, .. } => super::rust_p111::emit_rs_bit_not(expr, expected, ctx, st, uses),
        Expr::Unary { op: UnaryOp::Not, expr, .. } => {
            let bt = TypeExpr::named("Bool");
            Ok(format!("!({})", emit_rs_expr(expr, Some(&bt), ctx, st, uses)?))
        }
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => {
            if let Expr::IntLit(n, _) = expr.as_ref() {
                let neg = n.checked_neg().ok_or_else(|| unsupported(TARGET, "int literal overflow"))?;
                if exp_dec {
                    return rs_decimal_lit(&n.to_string(), true, uses);
                }
                return rs_int_lit_typed(neg, exp_w);
            }
            if let Expr::FloatLit(v, raw, _) = expr.as_ref() {
                if !v.is_finite() {
                    return Err(unsupported(TARGET, "non-finite float literal"));
                }
                if exp_dec {
                    return rs_decimal_lit(raw, true, uses);
                }
                let lit = if expected.is_some_and(|t| ctx.is_float32(t)) {
                    format_f32_lit(raw, "_f32")
                } else {
                    raw.to_string()
                };
                return Ok(format!("-({lit})"));
            }
            let val_ty = ctx.infer_expr_type(expr, &st.locals).or_else(|| expected.cloned());
            let inner = emit_rs_expr(expr, val_ty.as_ref(), ctx, st, uses)?;
            if val_ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) {
                uses.uses_decimal = true;
                return Ok(format!("({inner}).neg()"));
            }
            if let Some(w) = val_ty.as_ref().and_then(|t| ctx.int_width(t))
                && w.is_signed()
            {
                uses.arith_widths.insert(w);
                let (rt, _) = rs_int_info(w);
                return Ok(format!("sal_neg_{rt}({inner})"));
            }
            Ok(format!("-({inner})"))
        }
        Expr::Binary { op, lhs, rhs, .. } if op.is_bitwise() => super::rust_p111::emit_rs_bitwise((*op, lhs, rhs), expected, ctx, st, uses),
        Expr::Binary { op, lhs, rhs, .. } => emit_rs_binary(*op, lhs, rhs, expected, ctx, st, uses),
        Expr::FieldAccess { base, field, .. } => {
            let place = format!("{}.{}", emit_rs_place(base, ctx, st, uses)?, rs_ident(field));
            let clone_it = ctx
                .infer_expr_type(expr, &st.locals)
                .is_some_and(|t| rs_needs_clone(&t, ctx));
            Ok(if clone_it { format!("({place}).clone()") } else { place })
        }
        Expr::Call { callee, args, .. } => emit_rs_call(callee, args, expected, ctx, st, uses),
        Expr::MethodCall { method, .. } => {
            Err(unsupported(TARGET, format!("method call `.{method}(...)`")))
        }
    }
}
