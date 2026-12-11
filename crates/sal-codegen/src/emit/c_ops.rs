use super::c_expr::{CFnState, TARGET, c_type, emit_c_expr};
use super::c_runtime::{CUses, c_width_suffix, c_width_type};
use super::c_seq::{COperand, CSetup, emit_c_array_ctor, is_pure_c_literal};
use super::super::{
    CastKind, EmitContext, EmitError, check_call_aliasing, choice_has_payload, classify_cast,
    resolve_ctor_field, try_parse_decimal_expr, unsupported,
};
use sal_core::ast::{CallArg, Expr, Field, ParamMode, TypeExpr};
use sal_core::numeric::{Decimal128, IntWidth};

pub fn c_ident(name: &str) -> String {
    match name {
        "auto" | "break" | "case" | "char" | "const" | "continue" | "default" | "do" | "double"
        | "else" | "enum" | "extern" | "float" | "for" | "goto" | "if" | "inline" | "int"
        | "long" | "register" | "restrict" | "return" | "short" | "signed" | "sizeof"
        | "static" | "struct" | "switch" | "typedef" | "union" | "unsigned" | "void"
        | "volatile" | "while" | "_Alignas" | "_Alignof" | "_Atomic" | "_Bool" | "_Complex"
        | "_Generic" | "_Imaginary" | "_Noreturn" | "_Static_assert" | "_Thread_local"
        | "bool" | "true" | "false" | "alignas" | "alignof" | "constexpr" | "nullptr"
        | "static_assert" | "thread_local" | "typeof" | "typeof_unqual" => format!("sal_{name}"),
        _ => name.to_string(),
    }
}

pub fn c_int_lit_typed(n: i128, width: Option<IntWidth>) -> Result<String, EmitError> {
    if let Some(w) = width {
        if !w.in_range(n) {
            return Err(unsupported(TARGET, format!("integer literal `{n}` out of `{w:?}` range")));
        }
        return Ok(match (w, n) {
            (IntWidth::Int8, -128) => "INT8_MIN".to_string(),
            (IntWidth::Int16, -32_768) => "INT16_MIN".to_string(),
            (IntWidth::Int32, -2_147_483_648) => "INT32_MIN".to_string(),
            (IntWidth::Int64, -9_223_372_036_854_775_808) => "INT64_MIN".to_string(),
            (IntWidth::Int64, v) => format!("{v}LL"),
            (IntWidth::UInt64, v) => format!("{v}ULL"),
            (w, v) if w.is_signed() => format!("(({})({v}LL))", c_width_type(w)),
            (w, v) => format!("(({})({v}ULL))", c_width_type(w)),
        });
    }
    if n == i128::from(i64::MIN) {
        Ok("(-9223372036854775807LL - 1LL)".to_string())
    } else if (i128::from(i64::MIN)..=i128::from(i64::MAX)).contains(&n) {
        Ok(format!("{n}LL"))
    } else if (i128::from(i64::MAX) + 1..=i128::from(u64::MAX)).contains(&n) {
        Ok(format!("{n}ULL"))
    } else {
        Err(unsupported(TARGET, format!("integer literal `{n}` out of 64-bit range")))
    }
}

pub fn c_decimal_lit(dec: Decimal128, uses: &mut CUses) -> String {
    uses.uses_decimal = true;
    let m = dec.mantissa();
    let mag = m.unsigned_abs();
    let hi = (mag >> 64) as u64;
    let lo = mag as u64;
    format!("sal_dec_lit({}, {hi}ULL, {lo}ULL, {})", m < 0, dec.scale())
}

// @sace-calls sequence_operands is_pure_c_literal effect
fn emit_c_dec_builtin(
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Option<Result<String, EmitError>> {
    let dec_ty = TypeExpr::named("Decimal");
    let int_ty = TypeExpr::named("Int");
    let emit_pair = |arg_ty: &TypeExpr,
                     st: &mut CFnState<'_>,
                     uses: &mut CUses,
                     setup: &mut CSetup|
     -> Result<(String, String), EmitError> {
        let (e0, s0) = (setup.effects, setup.stmts.len());
        let a = emit_c_expr(&args[0].expr, Some(arg_ty), ctx, st, uses, setup)?;
        let op0 = COperand { ty: Some(arg_ty), pos: setup.stmts.len(), had_effect: setup.effects > e0 || setup.stmts.len() > s0, is_literal: is_pure_c_literal(&args[0].expr), is_edit: false };
        let (e1, s1) = (setup.effects, setup.stmts.len());
        let b = emit_c_expr(&args[1].expr, Some(arg_ty), ctx, st, uses, setup)?;
        let op1 = COperand { ty: Some(arg_ty), pos: setup.stmts.len(), had_effect: setup.effects > e1 || setup.stmts.len() > s1, is_literal: is_pure_c_literal(&args[1].expr), is_edit: false };
        let mut pair = [a, b];
        let _ = setup.sequence_operands(&mut pair, &[op0, op1], ctx, st, uses)?;
        let [a, b] = pair;
        Ok((a, b))
    };
    let res = match (callee, args.len()) {
        ("decimalFromInt", 1) => {
            uses.uses_decimal = true;
            emit_c_expr(&args[0].expr, Some(&int_ty), ctx, st, uses, setup)
                .map(|a| setup.effect(format!("sal_dec_from_i64({a})")))
        }
        ("decimalFromScaled", 2) => {
            uses.uses_decimal = true;
            emit_pair(&int_ty, st, uses, setup)
                .map(|(m, s)| setup.effect(format!("sal_dec_from_scaled({m}, {s})")))
        }
        ("decimalAdd" | "decimalSub" | "decimalMul" | "decimalEquals" | "decimalLessThan", 2) => {
            uses.uses_decimal = true;
            emit_pair(&dec_ty, st, uses, setup).map(|(a, b)| {
                let rendered = match callee {
                    "decimalAdd" => format!("sal_dec_add({a}, {b})"),
                    "decimalSub" => format!("sal_dec_sub({a}, {b})"),
                    "decimalMul" => format!("sal_dec_mul({a}, {b})"),
                    "decimalEquals" => format!("sal_dec_eq({a}, {b})"),
                    _ => format!("(sal_dec_cmp({a}, {b}) < 0)"),
                };
                setup.effect(rendered)
            })
        }
        ("decimalMantissa" | "decimalScale", 1) => {
            uses.uses_decimal = true;
            emit_c_expr(&args[0].expr, Some(&dec_ty), ctx, st, uses, setup).map(|d| {
                let helper = if callee == "decimalMantissa" {
                    "sal_dec_mantissa"
                } else {
                    "sal_dec_scale"
                };
                setup.effect(format!("{helper}({d})"))
            })
        }
        _ => return None,
    };
    Some(res)
}

// @sace-calls sequence_operands is_pure_c_literal
fn emit_c_ctor_fields(
    args: &[CallArg],
    fields: &[Field],
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Result<String, EmitError> {
    let mut vals = Vec::with_capacity(args.len());
    let mut ops = Vec::with_capacity(args.len());
    let mut resolved = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let field = resolve_ctor_field(a, idx, fields);
        resolved.push(field);
        let (e0, s0) = (setup.effects, setup.stmts.len());
        vals.push(emit_c_expr(&a.expr, field.map(|f| &f.ty), ctx, st, uses, setup)?);
        ops.push(COperand {
            ty: field.map(|f| &f.ty),
            pos: setup.stmts.len(),
            had_effect: setup.effects > e0 || setup.stmts.len() > s0,
            is_literal: is_pure_c_literal(&a.expr),
            is_edit: false,
        });
    }
    let _ = setup.sequence_operands(&mut vals, &ops, ctx, st, uses)?;
    let inits: Vec<String> = vals
        .into_iter()
        .zip(resolved)
        .map(|(v, field)| match field {
            Some(f) => format!(".{} = {v}", c_ident(&f.name)),
            None => v,
        })
        .collect();
    Ok(inits.join(", "))
}

// @sace-calls sequence_operands is_pure_c_literal effect
pub fn emit_c_call(
    callee: &str,
    args: &[CallArg],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Result<String, EmitError> {
    check_call_aliasing(args, TARGET)?;
    if let ("arrayLength", [arr]) = (callee, args) {
        // @sace-calls emit_c_array_length
        return super::c_p111::emit_c_array_length(&arr.expr, ctx, st, uses, setup);
    }
    // @sace-calls emit_c_p111_call
    if let Some(res) = super::c_p111::emit_c_p111_call(callee, args, expected, ctx, st, uses, setup) {
        return res;
    }
    if let Some(res) = emit_c_dec_builtin(callee, args, ctx, st, uses, setup) {
        return res;
    }
    if let Some(rec) = ctx.records.get(callee) {
        // @sace-calls emit_c_array_ctor
        if let Some(res) = emit_c_array_ctor((&c_ident(callee), "", None), args, &rec.fields, ctx, st, uses, setup) {
            return res;
        }
        let body = emit_c_ctor_fields(args, &rec.fields, ctx, st, uses, setup)?;
        return Ok(format!("({}){{ {body} }}", c_ident(callee)));
    }
    if let Some(choice_name) = ctx.variants.get(callee)
        && let Some(ch) = ctx.choices.get(choice_name)
        && let Some(variant) = ch.variants.iter().find(|v| v.name == callee)
    {
        let c_ch = c_ident(choice_name);
        let c_v = c_ident(callee);
        if !choice_has_payload(ch) {
            return Ok(format!("{c_ch}_{c_v}"));
        }
        if variant.fields.is_empty() {
            return Ok(format!("({c_ch}){{ .tag = {c_ch}_TAG_{c_v} }}"));
        }
        let tag = format!("{c_ch}_TAG_{c_v}");
        if let Some(res) = emit_c_array_ctor((&c_ch, &format!(".data.{c_v}"), Some(&tag)), args, &variant.fields, ctx, st, uses, setup) {
            return res;
        }
        let body = emit_c_ctor_fields(args, &variant.fields, ctx, st, uses, setup)?;
        return Ok(format!(
            "({c_ch}){{ .tag = {c_ch}_TAG_{c_v}, .data = {{ .{c_v} = {{ {body} }} }} }}"
        ));
    }
    let Some(sig) = ctx.functions.get(callee) else {
        return Err(unsupported(TARGET, format!("call to `{callee}`")));
    };
    let mut vals = Vec::with_capacity(args.len());
    let mut ops = Vec::with_capacity(args.len());
    let mut meta = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let param = sig.params.get(idx);
        let needs_read_rec =
            param.is_some_and(|p| p.mode == ParamMode::Read && ctx.is_record_type(&p.ty));
        let is_existing_ptr = matches!(
            &a.expr,
            Expr::Var(n, _) if st.record_ptrs.contains(n.as_str()) || st.scalar_ptrs.contains(n.as_str())
        );
        let is_array =
            param.is_some_and(|p| matches!(ctx.resolve_base(&p.ty), TypeExpr::Array { .. }));
        if a.mode == ParamMode::Edit {
            let ptr = if is_existing_ptr && let Expr::Var(n, _) = &a.expr {
                c_ident(n)
            } else {
                let v = emit_c_expr(&a.expr, param.map(|p| &p.ty), ctx, st, uses, setup)?;
                if is_array { v } else { format!("&{v}") }
            };
            vals.push(ptr);
            ops.push(COperand { ty: param.map(|p| &p.ty), pos: setup.stmts.len(), had_effect: false, is_literal: false, is_edit: true });
            meta.push((true, needs_read_rec, is_array, is_existing_ptr));
            continue;
        }
        let (e0, s0) = (setup.effects, setup.stmts.len());
        vals.push(emit_c_expr(&a.expr, param.map(|p| &p.ty), ctx, st, uses, setup)?);
        ops.push(COperand {
            ty: param.map(|p| &p.ty),
            pos: setup.stmts.len(),
            had_effect: setup.effects > e0 || setup.stmts.len() > s0,
            is_literal: is_pure_c_literal(&a.expr),
            is_edit: false,
        });
        meta.push((false, needs_read_rec, is_array, is_existing_ptr));
    }
    let hoisted = setup.sequence_operands(&mut vals, &ops, ctx, st, uses)?;
    let mut rendered = Vec::with_capacity(args.len());
    for ((idx, v), (is_edit, needs_read_rec, is_array, is_existing_ptr)) in
        vals.into_iter().enumerate().zip(meta)
    {
        if is_edit || !needs_read_rec || is_array {
            rendered.push(v);
        } else if hoisted[idx] {
            rendered.push(format!("&{v}"));
        } else if is_existing_ptr && let Expr::Var(n, _) = &args[idx].expr {
            rendered.push(c_ident(n));
        } else if matches!(args[idx].expr, Expr::Var(_, _) | Expr::FieldAccess { .. }) {
            rendered.push(format!("&{v}"));
        } else if let Some(p) = sig.params.get(idx) {
            let pt = c_type(&p.ty, ctx, uses)?;
            rendered.push(format!("(&(const {pt}[1]){{ {v} }}[0])"));
        } else {
            rendered.push(format!("&{v}"));
        }
    }
    Ok(setup.effect(format!("{}({})", c_ident(callee), rendered.join(", "))))
}

// @sace-calls effect
pub fn emit_c_cast(
    expr: &Expr,
    ty: &TypeExpr,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Result<String, EmitError> {
    if ctx.is_decimal(ty)
        && let Some(dec) = try_parse_decimal_expr(expr, TARGET)?
    {
        return Ok(c_decimal_lit(dec, uses));
    }
    let dst_base = ctx.resolve_base(ty);
    let dst_c = c_type(ty, ctx, uses)?;
    match classify_cast(expr, ty, ctx, &st.locals) {
        CastKind::Identity | CastKind::IntWiden { .. } | CastKind::FloatWiden => {
            return Ok(format!("({dst_c})({})", emit_c_expr(expr, None, ctx, st, uses, setup)?));
        }
        CastKind::Unsupported => {}
    }
    let src_ty = ctx
        .infer_expr_type(expr, &st.locals)
        .ok_or_else(|| unsupported(TARGET, format!("cast to `{ty}`")))?;
    let (TypeExpr::Named(sn), TypeExpr::Named(dn)) = (ctx.resolve_base(&src_ty), dst_base) else {
        return Err(unsupported(TARGET, format!("cast to `{ty}`")));
    };
    let inner = emit_c_expr(expr, Some(&src_ty), ctx, st, uses, setup)?;
    match (IntWidth::from_type_name(sn), IntWidth::from_type_name(dn), sn.as_str(), dn.as_str()) {
        (Some(sw), Some(dw), _, _) => {
            uses.int_casts.insert((sw, dw));
            Ok(setup.effect(format!("sal_cast_{}_{}({inner})", c_width_suffix(sw), c_width_suffix(dw))))
        }
        (None, Some(dw), "Float32" | "Float64" | "Float", _) => {
            let is_f32 = sn == "Float32";
            uses.float_to_int.insert((is_f32, dw));
            let ftag = if is_f32 { "f32" } else { "f64" };
            Ok(setup.effect(format!("sal_{ftag}_to_{}({inner})", c_width_suffix(dw))))
        }
        (Some(_), None, _, "Float32" | "Float64" | "Float")
        | (None, None, "Float64" | "Float", "Float32") => Ok(format!("({dst_c})({inner})")),
        (Some(sw), None, _, "Decimal") => {
            uses.uses_decimal = true;
            if sw.is_signed() {
                Ok(setup.effect(format!("sal_dec_from_i64((int64_t)({inner}))")))
            } else {
                Ok(setup.effect(format!("sal_dec_from_u64((uint64_t)({inner}))")))
            }
        }
        (None, None, "Float32" | "Float64" | "Float", "Decimal") => {
            uses.uses_decimal = true;
            uses.uses_dec_from_f64 = true;
            Ok(setup.effect(format!("sal_dec_from_f64((double)({inner}))")))
        }
        (None, Some(dw), "Decimal", _) => {
            uses.uses_decimal = true;
            if dw == IntWidth::Int64 {
                Ok(setup.effect(format!("sal_dec_to_i64({inner})")))
            } else if dw == IntWidth::UInt64 {
                Ok(setup.effect(format!("sal_dec_to_u64({inner})")))
            } else if dw.is_signed() {
                uses.int_casts.insert((IntWidth::Int64, dw));
                Ok(setup.effect(format!("sal_cast_i64_{}(sal_dec_to_i64({inner}))", c_width_suffix(dw))))
            } else {
                uses.int_casts.insert((IntWidth::UInt64, dw));
                Ok(setup.effect(format!("sal_cast_u64_{}(sal_dec_to_u64({inner}))", c_width_suffix(dw))))
            }
        }
        (None, None, "Decimal", "Float32" | "Float64" | "Float") => {
            uses.uses_decimal = true;
            if dn == "Float32" {
                Ok(setup.effect(format!("((float)sal_dec_to_f64({inner}))")))
            } else {
                Ok(setup.effect(format!("sal_dec_to_f64({inner})")))
            }
        }
        _ => Err(unsupported(TARGET, format!("cast to `{ty}`"))),
    }
}

#[cfg(test)]
mod tests {
    use super::c_ident;
    use crate::{EmitTarget, emit_module};
    use sal_core::{check_module, parse_module};
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    #[test]
    fn c11_keywords_escape_and_compile_under_cc() {
        assert_eq!(c_ident("add"), "add");
        assert_eq!(c_ident("sal_res"), "sal_res");
        let kws = [
            "default", "switch", "register", "restrict", "auto", "signed", "unsigned", "volatile",
            "goto", "sizeof", "static", "const", "void", "char", "double", "float", "int", "long",
            "short", "struct", "typedef", "union", "inline", "_Bool", "_Atomic", "bool",
        ];
        for kw in kws {
            assert_eq!(c_ident(kw), format!("sal_{kw}"));
            let src = format!(
                "record KwBox\n  {kw}: Int32\nend\n\
                 choice KwChoice\n  Empty\n  Wrap({kw}: Int32)\nend\n\
                 function {kw}(edit boxIn: KwBox, x: Int32) returns Int32\n  effects none\ndo\n\
                   boxIn.{kw} = boxIn.{kw} + x\n  return boxIn.{kw}\nend\n\
                 function readParam({kw}: Int32, boxIn: KwBox) returns Int32\n  effects none\ndo\n\
                   let mut v: Int32 = {kw} + boxIn.{kw}\n  return v\nend\n\
                 function probe(x: Int32) returns Int32\n  effects none\ndo\n\
                   let mut b: KwBox = KwBox({kw}: x)\n  let c: KwChoice = Wrap({kw}: x)\n\
                   match c\n    case Wrap(v)\n      return {kw}(edit b, v) + readParam(v, b)\n    case Empty\n      return 0\n  end\nend\n\
                 function matchBind(c: KwChoice) returns Int32\n  effects none\ndo\n\
                   match c\n    case Wrap({kw})\n      return {kw}\n    case Empty\n      return 0\n  end\nend\n"
            );
            let parsed = parse_module(&src);
            assert!(parsed.is_ok(), "parse failed for `{kw}`");
            let Ok(module) = parsed else { continue };
            assert!(check_module(&module).is_ok(), "check failed for `{kw}`");
            let emitted = emit_module(&module, EmitTarget::C);
            assert!(emitted.is_ok(), "emit C failed for `{kw}`");
            let Ok(emitted) = emitted else { continue };
            if let Ok(mut child) = Command::new("cc")
                .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-x", "c", "-", "-c", "-o", "/dev/null"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
            {
                if let Some(mut stdin) = child.stdin.take() {
                    assert!(stdin.write_all(emitted.as_bytes()).is_ok());
                }
                if let Ok(out) = child.wait_with_output() {
                    assert!(
                        out.status.success(),
                        "cc failed for `{kw}`:\n{}\n--- emitted ---\n{emitted}",
                        String::from_utf8_lossy(&out.stderr),
                    );
                }
            }
        }
    }
}
