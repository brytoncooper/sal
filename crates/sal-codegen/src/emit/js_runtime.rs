use super::JsFnState;
use super::js_expr::emit_js_expr;
use super::super::contracts::LoweredContracts;
use super::super::{EmitContext, EmitError, module_uses_decimal, unsupported};
use sal_core::ast::{BinOp, ContractClause, Expr, Item, Stmt, TypeExpr, UnaryOp};
use sal_core::numeric::{Decimal128, IntWidth};
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub fn js_ident(name: &str) -> String {
    match name {
        "arguments" | "await" | "break" | "case" | "catch" | "class" | "const" | "continue"
        | "debugger" | "default" | "delete" | "do" | "else" | "enum" | "eval" | "export"
        | "extends" | "false" | "finally" | "for" | "function" | "if" | "implements"
        | "import" | "in" | "instanceof" | "interface" | "let" | "new" | "null" | "package"
        | "private" | "protected" | "public" | "return" | "static" | "super" | "switch"
        | "this" | "throw" | "true" | "try" | "typeof" | "var" | "void" | "while" | "with"
        | "yield" => format!("sal_{name}"),
        _ => name.to_string(),
    }
}

pub fn emit_js_ensures_checks(
    out: &mut String,
    ensures: &[Expr],
    indent: usize,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let bool_ty = TypeExpr::named("Bool");
    for ens in ensures {
        let cond = emit_js_expr(ens, Some(&bool_ty), ctx, locals)?;
        let _ = writeln!(out, "{pad}if (!({cond})) throw new Error(\"SAL contract violation\");");
    }
    Ok(())
}

pub fn emit_js_entry_contracts(
    out: &mut String,
    lc: &LoweredContracts,
    st: &mut JsFnState<'_>,
) -> Result<(), EmitError> {
    let bool_ty = TypeExpr::named("Bool");
    for req in &lc.requires {
        let cond = emit_js_expr(req, Some(&bool_ty), st.ctx, &st.locals)?;
        let _ = writeln!(out, "  if (!({cond})) throw new Error(\"SAL contract violation\");");
    }
    for (old_name, old_expr) in &lc.old_bindings {
        let old_ty = st.ctx.infer_expr_type(old_expr, &st.locals);
        let mut val = emit_js_expr(old_expr, old_ty.as_ref(), st.ctx, &st.locals)?;
        if old_ty.as_ref().is_some_and(|t| is_composite_ty(t, st.ctx))
            && !is_fresh_ctor(old_expr, st.ctx)
        {
            val = format!("salClone({val})");
        }
        let _ = writeln!(out, "  const {old_name} = {val};");
        if let Some(ty) = old_ty {
            st.locals.insert(old_name.clone(), ty);
        }
    }
    Ok(())
}

pub fn emit_js_return(
    out: &mut String,
    value: Option<&Expr>,
    indent: usize,
    st: &JsFnState<'_>,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let is_unit = matches!(st.ctx.resolve_base(st.ret_ty), TypeExpr::Named(n) if n == "Unit");
    match value {
        Some(e) => {
            let mut v = emit_js_expr(e, Some(st.ret_ty), st.ctx, &st.locals)?;
            if is_composite_ty(st.ret_ty, st.ctx) && !is_fresh_ctor(e, st.ctx) {
                v = format!("salClone({v})");
            }
            if is_unit {
                if v != "undefined" {
                    let _ = writeln!(out, "{pad}{v};");
                }
                if !st.ensures.is_empty() {
                    emit_js_ensures_checks(out, st.ensures, indent, st.ctx, &st.locals)?;
                }
                let _ = writeln!(out, "{pad}return;");
            } else if st.ensures.is_empty() {
                let _ = writeln!(out, "{pad}return {v};");
            } else {
                let res_name = st.result_name;
                let mut ens_locals = st.locals.clone();
                ens_locals.insert(res_name.to_string(), st.ret_ty.clone());
                let _ = writeln!(out, "{pad}{{");
                let _ = writeln!(out, "{pad}  const {res_name} = {v};");
                emit_js_ensures_checks(out, st.ensures, indent + 2, st.ctx, &ens_locals)?;
                let _ = writeln!(out, "{pad}  return {res_name};");
                let _ = writeln!(out, "{pad}}}");
            }
        }
        None => {
            if !st.ensures.is_empty() {
                emit_js_ensures_checks(out, st.ensures, indent, st.ctx, &st.locals)?;
            }
            let _ = writeln!(out, "{pad}return;");
        }
    }
    Ok(())
}

pub const TARGET: &str = "js";

#[derive(Clone, Copy)]
pub enum JsNumKind {
    Int(IntWidth),
    Float(bool),
    Decimal,
}

const JS_INT_AND_MVS_PREAMBLE: &str = "\
function salChk(v, min, max) {
  if (v < min || v > max) throw new RangeError(\"SAL integer overflow\");
  return v;
}
function salAdd(a, b, min, max) { return salChk(a + b, min, max); }
function salSub(a, b, min, max) { return salChk(a - b, min, max); }
function salMul(a, b, min, max) { return salChk(a * b, min, max); }
function salDiv(a, b, min, max) {
  if (b === 0n) throw new RangeError(\"SAL division by zero\");
  return salChk(a / b, min, max);
}
function salRem(a, b, min, max) {
  if (b === 0n) throw new RangeError(\"SAL division by zero\");
  if (min < 0n && a === min && b === -1n) throw new RangeError(\"SAL integer overflow\");
  return salChk(a % b, min, max);
}
function salNeg(a, min, max) { return salChk(-a, min, max); }
function salCastInt(v, min, max) { return salChk(v, min, max); }
function salFloatToInt(v, min, max) {
  if (!Number.isFinite(v)) throw new RangeError(\"SAL float-to-int out of range\");
  return salChk(BigInt(Math.trunc(v)), min, max);
}
function salClone(v) {
  if (v === null || typeof v !== \"object\") return v;
  if (Array.isArray(v)) return v.map(salClone);
  const out = {};
  for (const k of Object.keys(v)) out[k] = salClone(v[k]);
  return out;
}
function salAssignObj(dst, src) {
  if (dst === src) return;
  for (const k of Object.keys(dst)) delete dst[k];
  Object.assign(dst, salClone(src));
}
function salEq(a, b) {
  if (a === null || b === null || typeof a !== \"object\" || typeof b !== \"object\") return a === b;
  const ka = Object.keys(a), kb = Object.keys(b);
  if (ka.length !== kb.length) return false;
  for (const k of ka) {
    if (!Object.prototype.hasOwnProperty.call(b, k) || !salEq(a[k], b[k])) return false;
  }
  return true;
}
";

const JS_DECIMAL_PREAMBLE: &str = "\
const SAL_DEC_MAX_COEFF = 9999999999999999999999999999999999n;
const SAL_DEC_MAX_SCALE = 28;
function salDecMk(m, s) {
  if (m === 0n) return { m: 0n, s: 0 };
  while (s > 0 && m % 10n === 0n) { m /= 10n; s -= 1; }
  if (s < 0 || s > SAL_DEC_MAX_SCALE) throw new RangeError(\"SAL decimal scale overflow\");
  const abs = m < 0n ? -m : m;
  if (abs > SAL_DEC_MAX_COEFF) throw new RangeError(\"SAL decimal overflow\");
  return { m, s };
}
function salDecAdd(a, b) {
  const s = a.s >= b.s ? a.s : b.s;
  return salDecMk(a.m * (10n ** BigInt(s - a.s)) + b.m * (10n ** BigInt(s - b.s)), s);
}
function salDecSub(a, b) { return salDecAdd(a, { m: -b.m, s: b.s }); }
function salDecMul(a, b) { return salDecMk(a.m * b.m, a.s + b.s); }
function salDecNeg(a) { return salDecMk(-a.m, a.s); }
function salDecCmp(a, b) {
  const s = a.s >= b.s ? a.s : b.s;
  const am = a.m * (10n ** BigInt(s - a.s));
  const bm = b.m * (10n ** BigInt(s - b.s));
  return am < bm ? -1 : am > bm ? 1 : 0;
}
function salDecFromInt(v) { return salDecMk(v, 0); }
function salDecParse(str) {
  const m = /^([+-]?)(\\d+)(?:\\.(\\d+))?(?:[eE]([+-]?\\d+))?$/.exec(str.trim());
  if (!m) throw new RangeError(\"SAL invalid decimal: \" + str);
  const frac = m[3] || \"\";
  const exp = m[4] ? Number(m[4]) : 0;
  let digits = BigInt(m[2] + frac);
  if (m[1] === \"-\") digits = -digits;
  let scale = frac.length - exp;
  if (scale < 0) {
    if (-scale > 34 && digits !== 0n) throw new RangeError(\"SAL decimal overflow\");
    digits *= 10n ** BigInt(-scale);
    scale = 0;
  }
  return salDecMk(digits, scale);
}
function salDecFromFloat(v) {
  if (!Number.isFinite(v)) throw new RangeError(\"SAL float-to-decimal out of range\");
  return salDecParse(String(v));
}
function salDecToInt(d, min, max) {
  const trunc = d.s === 0 ? d.m : d.m / (10n ** BigInt(d.s));
  return salChk(trunc, min, max);
}
function salDecToFloat(d) {
  if (d.m === 0n) return 0;
  const neg = d.m < 0n;
  const digits = (neg ? -d.m : d.m).toString();
  let str;
  if (d.s === 0) str = digits;
  else if (digits.length <= d.s) str = \"0.\" + \"0\".repeat(d.s - digits.length) + digits;
  else str = digits.slice(0, digits.length - d.s) + \".\" + digits.slice(digits.length - d.s);
  return Number(neg ? \"-\" + str : str);
}
";

pub fn emit_js_preamble(out: &mut String, has_runtime: bool, use_decimal: bool) {
    if has_runtime {
        out.push_str(JS_INT_AND_MVS_PREAMBLE);
        out.push_str(super::js_p111::JS_P111_PREAMBLE);
        out.push('\n');
    }
    if use_decimal {
        out.push_str(JS_DECIMAL_PREAMBLE);
        out.push('\n');
    }
}

pub fn validate_js_type(ty: &TypeExpr, ctx: &EmitContext) -> Result<(), EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "UInt64" | "UInt32" | "UInt16"
            | "UInt8" | "Float" | "Float64" | "Float32" | "Decimal" | "Bool" | "Unit"
            | "String" => Ok(()),
            "Bytes" => Err(unsupported(TARGET, "Bytes")),
            other if ctx.records.contains_key(other) || ctx.choices.contains_key(other) => Ok(()),
            other => Err(unsupported(TARGET, format!("type `{other}`"))),
        },
        TypeExpr::Generic { name, args } => match (name.as_str(), args.as_slice()) {
            ("Slice", [elem]) => validate_js_type(elem, ctx),
            _ => Err(unsupported(TARGET, format!("generic type `{name}`"))),
        },
        TypeExpr::Array { elem, .. } => validate_js_type(elem, ctx),
    }
}

pub fn classify_js_num(ty: &TypeExpr, ctx: &EmitContext) -> Option<JsNumKind> {
    let TypeExpr::Named(name) = ctx.resolve_base(ty) else {
        return None;
    };
    if let Some(w) = IntWidth::from_type_name(name) {
        return Some(JsNumKind::Int(w));
    }
    match name.as_str() {
        "Float32" => Some(JsNumKind::Float(true)),
        "Float" | "Float64" => Some(JsNumKind::Float(false)),
        "Decimal" => Some(JsNumKind::Decimal),
        _ => None,
    }
}

pub fn is_composite_ty(ty: &TypeExpr, ctx: &EmitContext) -> bool {
    matches!(
        ctx.resolve_base(ty),
        TypeExpr::Named(n) if ctx.records.contains_key(n) || ctx.choices.contains_key(n)
    ) || matches!(ctx.resolve_base(ty), TypeExpr::Array { .. })
}

pub fn is_fresh_ctor(expr: &Expr, ctx: &EmitContext) -> bool {
    matches!(expr, Expr::ArrayLit { .. }) || matches!(
        expr,
        Expr::Call { callee, .. }
            if ctx.records.contains_key(callee) || ctx.variants.contains_key(callee)
    )
}

pub fn int_bounds_args(w: IntWidth) -> String {
    format!("{}n, {}n", w.min_val(), w.max_val())
}

pub fn emit_decimal_lit(raw: &str, neg: bool) -> Result<String, EmitError> {
    let text = if neg { format!("-{raw}") } else { raw.to_string() };
    let dec = Decimal128::parse_str(&text)
        .map_err(|e| unsupported(TARGET, format!("Decimal literal `{text}`: {e}")))?
        .normalize();
    Ok(format!("{{ m: {}n, s: {} }}", dec.mantissa(), dec.scale()))
}

pub fn emit_decimal_int(n: i128) -> Result<String, EmitError> {
    let dec = Decimal128::from_scaled(n, 0)
        .map_err(|e| unsupported(TARGET, format!("Decimal literal `{n}`: {e}")))?
        .normalize();
    Ok(format!("{{ m: {}n, s: {} }}", dec.mantissa(), dec.scale()))
}

pub fn resolve_expr_type(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Option<TypeExpr> {
    if expr.is_untyped_numeric()
        && let Some(exp) = expected
        && classify_js_num(exp, ctx).is_some()
    {
        return Some(exp.clone());
    }
    match expr {
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem,
            lhs,
            rhs,
            ..
        } => {
            if !lhs.is_untyped_numeric() {
                resolve_expr_type(lhs, expected, ctx, locals)
            } else if !rhs.is_untyped_numeric() {
                resolve_expr_type(rhs, expected, ctx, locals)
            } else {
                expected
                    .filter(|t| classify_js_num(t, ctx).is_some())
                    .cloned()
                    .or_else(|| ctx.infer_expr_type(expr, locals))
            }
        }
        Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => {
            resolve_expr_type(inner, expected, ctx, locals)
        }
        _ => ctx.infer_expr_type(expr, locals),
    }
}

fn expr_uses_decimal(expr: &Expr, ctx: &EmitContext) -> bool {
    match expr {
        Expr::Cast { expr: inner, ty, .. } => ctx.is_decimal(ty) || expr_uses_decimal(inner, ctx),
        Expr::UnitWrap { expr: inner, unit, .. } => {
            ctx.units.get(unit).is_some_and(|b| ctx.is_decimal(b)) || expr_uses_decimal(inner, ctx)
        }
        Expr::Unary { expr: inner, .. }
        | Expr::FieldAccess { base: inner, .. }
        | Expr::Old { expr: inner, .. } => expr_uses_decimal(inner, ctx),
        Expr::Binary { lhs, rhs, .. } => expr_uses_decimal(lhs, ctx) || expr_uses_decimal(rhs, ctx),
        Expr::Call { args, .. } => args.iter().any(|a| expr_uses_decimal(&a.expr, ctx)),
        _ => false,
    }
}

fn stmts_use_decimal(stmts: &[Stmt], ctx: &EmitContext) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { ty, value, .. } => {
            ty.as_ref().is_some_and(|t| ctx.is_decimal(t)) || expr_uses_decimal(value, ctx)
        }
        Stmt::Assign { target, value, .. } => expr_uses_decimal(target, ctx) || expr_uses_decimal(value, ctx),
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_uses_decimal(cond, ctx) || stmts_use_decimal(then_body, ctx) || stmts_use_decimal(else_body, ctx)
        }
        Stmt::While { cond, body, .. } => expr_uses_decimal(cond, ctx) || stmts_use_decimal(body, ctx),
        Stmt::ForRange { start, end, body, .. } => {
            expr_uses_decimal(start, ctx) || expr_uses_decimal(end, ctx) || stmts_use_decimal(body, ctx)
        }
        Stmt::Break(_) | Stmt::Continue(_) => false,
        Stmt::Match { scrutinee, arms, .. } => {
            expr_uses_decimal(scrutinee, ctx) || arms.iter().any(|a| stmts_use_decimal(&a.body, ctx))
        }
        Stmt::Return { value, .. } => value.as_ref().is_some_and(|e| expr_uses_decimal(e, ctx)),
        Stmt::Expr { expr, .. } => expr_uses_decimal(expr, ctx),
    })
}

pub fn module_uses_decimal_anywhere(items: &[&Item], ctx: &EmitContext) -> bool {
    module_uses_decimal(items, ctx)
        || items.iter().copied().any(|item| match item {
            Item::Fn(f) => {
                stmts_use_decimal(&f.body, ctx)
                    || f.contracts.iter().any(|c| match c {
                        ContractClause::Requires(e, _) | ContractClause::Ensures(e, _) => {
                            expr_uses_decimal(e, ctx)
                        }
                    })
            }
            _ => false,
        })
}
