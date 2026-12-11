use super::c_ops::{c_decimal_lit, c_ident, c_int_lit_typed, emit_c_call, emit_c_cast};
use super::{c_p112::{c_str_lit, c_string_cmp}, c_runtime::{CUses, c_width_suffix}};
use super::c_seq::{COperand, CSetup, is_pure_c_literal};
use super::super::contracts::LoweredContracts;
use super::super::{
    EmitContext, EmitError, choice_has_payload, format_f32_lit, parse_decimal_lit, unsupported,
};
use sal_core::ast::{BinOp, Expr, TypeExpr, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub const TARGET: &str = "c";

pub struct CFnState<'a> {
    pub record_ptrs: BTreeSet<&'a str>,
    pub scalar_ptrs: BTreeSet<&'a str>,
    pub locals: BTreeMap<String, TypeExpr>,
    pub ret_ty: &'a TypeExpr,
    pub tmp_counter: usize,
    pub ensures: &'a [Expr],
    pub result_name: &'a str,
    pub loops: super::c_p111::CLoops,
}

pub fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let bytes = s.as_bytes();
        if bytes.len() < 2 || bytes[0] != b'(' || bytes[bytes.len() - 1] != b')' {
            return s;
        }
        let mut depth = 0usize;
        let mut in_str = false;
        let mut escaped = false;
        let mut wraps_all = true;
        for (i, &b) in bytes.iter().enumerate() {
            if in_str {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    in_str = false;
                }
                continue;
            }
            match b {
                b'"' => in_str = true,
                b'(' => depth += 1,
                b')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && i + 1 < bytes.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && depth == 0 {
            s = &s[1..s.len() - 1];
        } else {
            return s;
        }
    }
}

pub fn c_type(ty: &TypeExpr, ctx: &EmitContext, uses: &mut CUses) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Int64" => Ok("int64_t".to_string()),
            "Int32" => Ok("int32_t".to_string()),
            "Int16" => Ok("int16_t".to_string()),
            "Int8" => Ok("int8_t".to_string()),
            "UInt64" => Ok("uint64_t".to_string()),
            "UInt32" => Ok("uint32_t".to_string()),
            "UInt16" => Ok("uint16_t".to_string()),
            "UInt8" => Ok("uint8_t".to_string()),
            "Float" | "Float64" => Ok("double".to_string()),
            "Float32" => Ok("float".to_string()),
            "Bool" => Ok("bool".to_string()),
            "Unit" => Ok("void".to_string()),
            "String" => Ok("const char*".to_string()),
            "Decimal" => {
                uses.uses_decimal = true;
                Ok("SalDecimal".to_string())
            }
            "Bytes" => Err(unsupported(TARGET, "Bytes")),
            other if ctx.records.contains_key(other) || ctx.choices.contains_key(other) => {
                Ok(c_ident(other))
            }
            other => Err(unsupported(TARGET, format!("type `{other}`"))),
        },
        TypeExpr::Generic { name, args } => super::c_p112::c_generic_type(name, args, ctx, uses),
        TypeExpr::Array { .. } => Err(unsupported(TARGET, "Array value type")),
    }
}

pub fn c_decl(
    ty: &TypeExpr,
    name: &str,
    ctx: &EmitContext,
    uses: &mut CUses,
) -> Result<String, EmitError> {
    let mut cur = ty;
    let mut declarator = c_ident(name);
    while let TypeExpr::Array { elem, size } = ctx.resolve_base(cur) {
        if *size == 0 {
            return Err(unsupported(TARGET, "zero-length Array"));
        }
        let _ = write!(declarator, "[{size}]");
        cur = elem;
    }
    Ok(format!("{} {declarator}", c_type(cur, ctx, uses)?))
}

fn c_zero_value(c_ty: &str) -> String {
    match c_ty {
        "bool" => "false".to_string(),
        "int8_t" | "int16_t" | "int32_t" | "int64_t" | "uint8_t" | "uint16_t" | "uint32_t"
        | "uint64_t" => "0".to_string(),
        "float" => "0.0f".to_string(),
        "double" => "0.0".to_string(),
        "const char*" => "(const char*)0".to_string(),
        "SalDecimal" => "(SalDecimal){ 0, 0 }".to_string(),
        other => format!("({other}){{0}}"),
    }
}

fn c_contract_trap(
    ret_ty: &TypeExpr,
    ctx: &EmitContext,
    uses: &mut CUses,
) -> Result<String, EmitError> {
    if uses.fault_flag {
        let ret_c = c_type(ret_ty, ctx, uses)?;
        if ret_c == "void" {
            Ok("sal_fault = 1; sal_fault_code = 4; return;".to_string())
        } else {
            Ok(format!(
                "sal_fault = 1; sal_fault_code = 4; return {};",
                c_zero_value(&ret_c)
            ))
        }
    } else {
        uses.uses_abort = true;
        Ok("abort();".to_string())
    }
}

// @sace-calls flush
pub fn emit_c_contract_checks(
    out: &mut String,
    exprs: &[Expr],
    indent: usize,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let bt = TypeExpr::named("Bool");
    let trap = c_contract_trap(st.ret_ty, ctx, uses)?;
    for expr in exprs {
        let mut setup = CSetup::default();
        let cond = emit_c_expr(expr, Some(&bt), ctx, st, uses, &mut setup)?;
        setup.flush(out, &pad);
        let inner = strip_outer_parens(&cond);
        let _ = writeln!(out, "{pad}if (!({inner})) {{ {trap} }}");
    }
    Ok(())
}

// @sace-calls flush
pub fn emit_c_entry_contracts(
    out: &mut String,
    lc: &LoweredContracts,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    if !lc.requires.is_empty() {
        emit_c_contract_checks(out, &lc.requires, 4, ctx, st, uses)?;
    }
    for (name, expr) in &lc.old_bindings {
        let ty = ctx
            .infer_expr_type(expr, &st.locals)
            .ok_or_else(|| unsupported(TARGET, format!("untyped old(...) snapshot `{name}`")))?;
        let decl = c_decl(&ty, name, ctx, uses)?;
        let mut setup = CSetup::default();
        let rhs = emit_c_expr(expr, Some(&ty), ctx, st, uses, &mut setup)?;
        setup.flush(out, "    ");
        if matches!(ctx.resolve_base(&ty), TypeExpr::Array { .. }) {
            uses.uses_memcpy = true;
            let _ = writeln!(out, "    {decl}; memcpy({name}, {rhs}, sizeof({name}));");
        } else {
            let _ = writeln!(out, "    const {decl} = {rhs};");
        }
        st.record_ptrs.remove(name.as_str());
        st.scalar_ptrs.remove(name.as_str());
        st.locals.insert(name.clone(), ty);
    }
    Ok(())
}

// @sace-calls flush
pub fn emit_c_return(
    out: &mut String,
    value: Option<&Expr>,
    indent: usize,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    if matches!(ctx.resolve_base(st.ret_ty), TypeExpr::Named(n) if n == "Unit") {
        if let Some(e) = value
            && !matches!(e, Expr::Var(name, _) if name == "Unit")
        {
            let mut setup = CSetup::default();
            let v = emit_c_expr(e, Some(st.ret_ty), ctx, st, uses, &mut setup)?;
            setup.flush(out, &pad);
            let _ = writeln!(out, "{pad}{v};");
        }
        if !st.ensures.is_empty() {
            emit_c_contract_checks(out, st.ensures, indent, ctx, st, uses)?;
        }
        let _ = writeln!(out, "{pad}return;");
        return Ok(());
    }
    if st.ensures.is_empty() {
        match value {
            Some(e) => {
                let mut setup = CSetup::default();
                let val = emit_c_expr(e, Some(st.ret_ty), ctx, st, uses, &mut setup)?;
                setup.flush(out, &pad);
                let _ = writeln!(out, "{pad}return {val};");
            }
            None => {
                let _ = writeln!(out, "{pad}return;");
            }
        }
        return Ok(());
    }
    match value {
        Some(e) => {
            let mut setup = CSetup::default();
            let val = emit_c_expr(e, Some(st.ret_ty), ctx, st, uses, &mut setup)?;
            let res_name = st.result_name;
            let ret_decl = c_decl(st.ret_ty, res_name, ctx, uses)?;
            let _ = writeln!(out, "{pad}{{");
            setup.flush(out, &format!("{pad}    "));
            let _ = writeln!(out, "{pad}    const {ret_decl} = {val};");
            let prev_local = st.locals.insert(res_name.to_string(), st.ret_ty.clone());
            let (prev_rec, prev_scalar) = (st.record_ptrs.remove(res_name), st.scalar_ptrs.remove(res_name));
            let check_res = emit_c_contract_checks(out, st.ensures, indent + 4, ctx, st, uses);
            match prev_local {
                Some(prev) => { st.locals.insert(res_name.to_string(), prev); }
                None => { st.locals.remove(res_name); }
            }
            if prev_rec { st.record_ptrs.insert(res_name); }
            if prev_scalar { st.scalar_ptrs.insert(res_name); }
            check_res?;
            let _ = writeln!(out, "{pad}    return {res_name};");
            let _ = writeln!(out, "{pad}}}");
        }
        None => {
            emit_c_contract_checks(out, st.ensures, indent, ctx, st, uses)?;
            let _ = writeln!(out, "{pad}return;");
        }
    }
    Ok(())
}

fn c_float_lit(raw: &str, expected: Option<&TypeExpr>, ctx: &EmitContext) -> String {
    if expected.is_some_and(|t| ctx.is_float32(t)) {
        format_f32_lit(raw, "f")
    } else {
        raw.to_string()
    }
}

// @sace-calls wrap_short_circuit sequence_operands is_pure_c_literal effect
// @sace-calls c_string_cmp
fn emit_c_binary(
    (op, lhs, rhs): (BinOp, &Expr, &Expr),
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Result<String, EmitError> {
    if matches!(op, BinOp::And | BinOp::Or) {
        let bt = TypeExpr::named("Bool");
        let l = emit_c_expr(lhs, Some(&bt), ctx, st, uses, setup)?;
        let rhs_start = setup.stmts.len();
        let r = emit_c_expr(rhs, Some(&bt), ctx, st, uses, setup)?;
        if setup.stmts.len() == rhs_start {
            return Ok(format!("({l} {} {r})", if op == BinOp::And { "&&" } else { "||" }));
        }
        return Ok(setup.wrap_short_circuit(op == BinOp::And, &l, &r, rhs_start, st));
    }
    let is_arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
    let op_ty = ctx.binary_operand_type(op, lhs, rhs, expected, &st.locals);
    if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) && op_ty.as_ref().is_some_and(|t| ctx.resolve_base(t) == &TypeExpr::named("String")) {
        return c_string_cmp(op, lhs, rhs, ctx, st, uses, setup);
    }
    let l_ty = op_ty.clone().or_else(|| ctx.infer_expr_type(lhs, &st.locals));
    let r_ty = op_ty.clone().or_else(|| ctx.infer_expr_type(rhs, &st.locals));
    let (e0, s0) = (setup.effects, setup.stmts.len());
    let l = emit_c_expr(lhs, op_ty.as_ref(), ctx, st, uses, setup)?;
    let op0 = COperand { ty: l_ty.as_ref(), pos: setup.stmts.len(), had_effect: setup.effects > e0 || setup.stmts.len() > s0, is_literal: is_pure_c_literal(lhs), is_edit: false };
    let (e1, s1) = (setup.effects, setup.stmts.len());
    let r = emit_c_expr(rhs, op_ty.as_ref(), ctx, st, uses, setup)?;
    let op1 = COperand { ty: r_ty.as_ref(), pos: setup.stmts.len(), had_effect: setup.effects > e1 || setup.stmts.len() > s1, is_literal: is_pure_c_literal(rhs), is_edit: false };
    let mut pair = [l, r];
    let _ = setup.sequence_operands(&mut pair, &[op0, op1], ctx, st, uses)?;
    let [l, r] = pair;
    if op_ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) {
        uses.uses_decimal = true;
        let rendered = match op {
            BinOp::Add => format!("sal_dec_add({l}, {r})"),
            BinOp::Sub => format!("sal_dec_sub({l}, {r})"),
            BinOp::Mul => format!("sal_dec_mul({l}, {r})"),
            BinOp::Eq => format!("sal_dec_eq({l}, {r})"),
            BinOp::Ne => format!("(!sal_dec_eq({l}, {r}))"),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => format!("(sal_dec_cmp({l}, {r}) {op} 0)"),
            _ => return Err(unsupported(TARGET, format!("Decimal `{op}`"))),
        };
        return Ok(setup.effect(rendered));
    }
    if is_arith && let Some(w) = op_ty.as_ref().and_then(|t| ctx.int_width(t)) {
        uses.arith_widths.insert(w);
        let tag = match op { BinOp::Add => "add", BinOp::Sub => "sub", BinOp::Mul => "mul", BinOp::Div => "div", _ => "rem" };
        return Ok(setup.effect(format!("sal_{tag}_{}({l}, {r})", c_width_suffix(w))));
    }
    Ok(format!("({l} {op} {r})"))
}

// @sace-calls effect
// @sace-calls c_str_lit
// @sace-calls emit_c_array_lit
// @sace-calls emit_c_bit_not
// @sace-calls emit_c_bitwise
pub fn emit_c_expr(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Result<String, EmitError> {
    match expr {
        Expr::IntLit(n, _) => {
            if expected.is_some_and(|t| ctx.is_decimal(t)) {
                return Ok(c_decimal_lit(parse_decimal_lit(&n.to_string(), false, TARGET)?, uses));
            }
            c_int_lit_typed(*n, expected.and_then(|t| ctx.int_width(t)))
        }
        Expr::FloatLit(v, raw, _) => {
            if !v.is_finite() {
                return Err(unsupported(TARGET, "non-finite float literal"));
            }
            if expected.is_some_and(|t| ctx.is_decimal(t)) {
                return Ok(c_decimal_lit(parse_decimal_lit(raw, false, TARGET)?, uses));
            }
            Ok(c_float_lit(raw, expected, ctx))
        }
        Expr::BoolLit(b, _) => Ok(b.to_string()),
        Expr::StrLit(s, _) => c_str_lit(s),
        Expr::Var(v, _) => {
            if !st.locals.contains_key(v)
                && let Some(choice) = ctx.variants.get(v)
                && let Some(ch) = ctx.choices.get(choice)
            {
                let c_ch = c_ident(choice);
                let c_v = c_ident(v);
                return Ok(if choice_has_payload(ch) {
                    format!("({c_ch}){{ .tag = {c_ch}_TAG_{c_v} }}")
                } else {
                    format!("{c_ch}_{c_v}")
                });
            }
            let cv = c_ident(v);
            if st.scalar_ptrs.contains(v.as_str()) || st.record_ptrs.contains(v.as_str()) {
                return Ok(format!("(*{cv})"));
            }
            Ok(cv)
        }
        Expr::UnitWrap { expr, unit, .. } => {
            let base = ctx
                .units
                .get(unit)
                .ok_or_else(|| unsupported(TARGET, format!("unknown unit `{unit}`")))?;
            let _ = c_type(base, ctx, uses)?;
            emit_c_expr(expr, Some(base), ctx, st, uses, setup)
        }
        Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
        Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
        Expr::If { .. } | Expr::Match { .. } => Err(unsupported(TARGET, "if/match expressions")),
        Expr::ArrayLit { elements, .. } => super::c_p111::emit_c_array_lit(elements, expected, ctx, st, uses, setup),
        Expr::Cast { expr, ty, .. } => emit_c_cast(expr, ty, ctx, st, uses, setup),
        Expr::Unary { op: UnaryOp::BitNot, expr, .. } => super::c_p111::emit_c_bit_not(expr, expected, ctx, st, uses, setup),
        Expr::Unary { op: UnaryOp::Not, expr, .. } => {
            let bt = TypeExpr::named("Bool");
            Ok(format!("!({})", emit_c_expr(expr, Some(&bt), ctx, st, uses, setup)?))
        }
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => {
            if let Expr::IntLit(n, _) = expr.as_ref() {
                let neg = n.checked_neg().ok_or_else(|| unsupported(TARGET, "int literal overflow"))?;
                if expected.is_some_and(|t| ctx.is_decimal(t)) {
                    return Ok(c_decimal_lit(parse_decimal_lit(&n.to_string(), true, TARGET)?, uses));
                }
                return c_int_lit_typed(neg, expected.and_then(|t| ctx.int_width(t)));
            }
            if let Expr::FloatLit(v, raw, _) = expr.as_ref() {
                if !v.is_finite() {
                    return Err(unsupported(TARGET, "non-finite float literal"));
                }
                if expected.is_some_and(|t| ctx.is_decimal(t)) {
                    return Ok(c_decimal_lit(parse_decimal_lit(raw, true, TARGET)?, uses));
                }
                return Ok(format!("-({})", c_float_lit(raw, expected, ctx)));
            }
            let val_ty = ctx.infer_expr_type(expr, &st.locals).or_else(|| expected.cloned());
            let inner = emit_c_expr(expr, val_ty.as_ref(), ctx, st, uses, setup)?;
            if val_ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) {
                uses.uses_decimal = true;
                return Ok(setup.effect(format!("sal_dec_neg({inner})")));
            }
            if let Some(w) = val_ty.as_ref().and_then(|t| ctx.int_width(t)) && w.is_signed() {
                uses.arith_widths.insert(w);
                return Ok(setup.effect(format!("sal_neg_{}({inner})", c_width_suffix(w))));
            }
            Ok(format!("-({inner})"))
        }
        Expr::Binary { op, lhs, rhs, .. } if op.is_bitwise() => super::c_p111::emit_c_bitwise((*op, lhs, rhs), expected, ctx, st, uses, setup),
        Expr::Binary { op, lhs, rhs, .. } => emit_c_binary((*op, lhs, rhs), expected, ctx, st, uses, setup),
        Expr::FieldAccess { base, field, .. } => {
            let cf = c_ident(field);
            if let Expr::Var(v, _) = base.as_ref() && st.record_ptrs.contains(v.as_str()) {
                return Ok(format!("{}->{cf}", c_ident(v)));
            }
            Ok(format!("{}.{cf}", emit_c_expr(base, None, ctx, st, uses, setup)?))
        }
        Expr::Call { callee, args, .. } => emit_c_call(callee, args, expected, ctx, st, uses, setup),
        Expr::MethodCall { method, .. } => {
            Err(unsupported(TARGET, format!("method call `.{method}(...)`")))
        }
    }
}
