use super::c_expr::{CFnState, TARGET, c_choice_has_payload, c_infer_type, c_type, emit_c_expr};
use super::c_runtime::{CUses, c_width_suffix, c_width_type};
use super::super::{CastKind, EmitContext, EmitError, check_call_aliasing, classify_cast, unsupported};
use sal_core::ast::{CallArg, Expr, Field, Item, Module, ParamMode, TypeExpr, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};
use sal_core::numeric::{Decimal128, IntWidth};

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

pub fn c_decimal_lit(raw: &str, neg: bool, uses: &mut CUses) -> Result<String, EmitError> {
    let text = if neg { format!("-{raw}") } else { raw.to_string() };
    let dec = Decimal128::parse_str(&text)
        .map_err(|_| unsupported(TARGET, format!("invalid Decimal literal `{text}`")))?;
    uses.uses_decimal = true;
    let m = dec.mantissa();
    let mag = m.unsigned_abs();
    let hi = (mag >> 64) as u64;
    let lo = mag as u64;
    Ok(format!("sal_dec_lit({}, {hi}ULL, {lo}ULL, {})", m < 0, dec.scale()))
}

fn emit_c_dec_builtin(
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    st: &CFnState<'_>,
    uses: &mut CUses,
) -> Option<Result<String, EmitError>> {
    let dec_ty = TypeExpr::named("Decimal");
    let int_ty = TypeExpr::named("Int");
    let res = match (callee, args.len()) {
        ("decimalFromInt", 1) => {
            uses.uses_decimal = true;
            emit_c_expr(&args[0].expr, Some(&int_ty), ctx, st, uses)
                .map(|a| format!("sal_dec_from_i64({a})"))
        }
        ("decimalFromScaled", 2) => {
            uses.uses_decimal = true;
            emit_c_expr(&args[0].expr, Some(&int_ty), ctx, st, uses).and_then(|m| {
                emit_c_expr(&args[1].expr, Some(&int_ty), ctx, st, uses)
                    .map(|s| format!("sal_dec_from_scaled({m}, {s})"))
            })
        }
        ("decimalAdd" | "decimalSub" | "decimalMul" | "decimalEquals" | "decimalLessThan", 2) => {
            uses.uses_decimal = true;
            emit_c_expr(&args[0].expr, Some(&dec_ty), ctx, st, uses).and_then(|a| {
                emit_c_expr(&args[1].expr, Some(&dec_ty), ctx, st, uses).map(|b| match callee {
                    "decimalAdd" => format!("sal_dec_add({a}, {b})"),
                    "decimalSub" => format!("sal_dec_sub({a}, {b})"),
                    "decimalMul" => format!("sal_dec_mul({a}, {b})"),
                    "decimalEquals" => format!("sal_dec_eq({a}, {b})"),
                    _ => format!("(sal_dec_cmp({a}, {b}) < 0)"),
                })
            })
        }
        ("decimalMantissa" | "decimalScale", 1) => {
            uses.uses_decimal = true;
            emit_c_expr(&args[0].expr, Some(&dec_ty), ctx, st, uses).map(|d| {
                let helper = if callee == "decimalMantissa" {
                    "sal_dec_mantissa"
                } else {
                    "sal_dec_scale"
                };
                format!("{helper}({d})")
            })
        }
        _ => return None,
    };
    Some(res)
}

fn emit_c_ctor_fields(
    args: &[CallArg],
    fields: &[Field],
    ctx: &EmitContext,
    st: &CFnState<'_>,
    uses: &mut CUses,
) -> Result<String, EmitError> {
    let mut inits = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let field = match &a.name {
            Some(n) => fields.iter().find(|f| f.name == *n),
            None => fields.get(idx),
        };
        let v = emit_c_expr(&a.expr, field.map(|f| &f.ty), ctx, st, uses)?;
        inits.push(match field {
            Some(f) => format!(".{} = {v}", f.name),
            None => v,
        });
    }
    Ok(inits.join(", "))
}

pub fn emit_c_call(
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    st: &CFnState<'_>,
    uses: &mut CUses,
) -> Result<String, EmitError> {
    check_call_aliasing(args, TARGET)?;
    if callee == "arrayLength" && args.len() == 1 {
        let arr_ty = c_infer_type(&args[0].expr, ctx, &st.locals)
            .ok_or_else(|| unsupported(TARGET, "arrayLength on unknown type"))?;
        if let TypeExpr::Array { size, .. } = ctx.resolve_base(&arr_ty) {
            return Ok(format!("{size}LL"));
        }
        return Err(unsupported(TARGET, "arrayLength on non-Array"));
    }
    if callee == "arrayGet" && args.len() == 2 {
        let arr_ty = c_infer_type(&args[0].expr, ctx, &st.locals)
            .ok_or_else(|| unsupported(TARGET, "arrayGet on unknown type"))?;
        if let TypeExpr::Array { size, .. } = ctx.resolve_base(&arr_ty)
            && let Expr::IntLit(idx, _) = args[1].expr
            && (0..(*size as i128)).contains(&idx)
        {
            return Ok(format!("({}[{idx}])", emit_c_expr(&args[0].expr, None, ctx, st, uses)?));
        }
        return Err(unsupported(TARGET, "dynamic bounds-checked arrayGet"));
    }
    if let Some(res) = emit_c_dec_builtin(callee, args, ctx, st, uses) {
        return res;
    }
    if let Some(rec) = ctx.records.get(callee) {
        let body = emit_c_ctor_fields(args, &rec.fields, ctx, st, uses)?;
        return Ok(format!("({callee}){{ {body} }}"));
    }
    if let Some(choice_name) = ctx.variants.get(callee)
        && let Some(ch) = ctx.choices.get(choice_name)
        && let Some(variant) = ch.variants.iter().find(|v| v.name == callee)
    {
        if !c_choice_has_payload(ch) {
            return Ok(format!("{choice_name}_{callee}"));
        }
        if variant.fields.is_empty() {
            return Ok(format!("({choice_name}){{ .tag = {choice_name}_TAG_{callee} }}"));
        }
        let body = emit_c_ctor_fields(args, &variant.fields, ctx, st, uses)?;
        return Ok(format!(
            "({choice_name}){{ .tag = {choice_name}_TAG_{callee}, .data = {{ .{callee} = {{ {body} }} }} }}"
        ));
    }
    let Some(sig) = ctx.functions.get(callee) else {
        return Err(unsupported(TARGET, format!("call to `{callee}`")));
    };
    let mut rendered = Vec::with_capacity(args.len());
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
        if (a.mode == ParamMode::Edit || needs_read_rec)
            && is_existing_ptr
            && let Expr::Var(n, _) = &a.expr
        {
            rendered.push(n.clone());
            continue;
        }
        let v = emit_c_expr(&a.expr, param.map(|p| &p.ty), ctx, st, uses)?;
        if a.mode == ParamMode::Edit && !is_array {
            rendered.push(format!("&{v}"));
        } else if needs_read_rec && !is_array {
            if matches!(a.expr, Expr::Var(_, _) | Expr::FieldAccess { .. }) {
                rendered.push(format!("&{v}"));
            } else if let Some(p) = param {
                let pt = c_type(&p.ty, ctx, uses)?;
                rendered.push(format!("(&(const {pt}[1]){{ {v} }}[0])"));
            } else {
                rendered.push(format!("&{v}"));
            }
        } else {
            rendered.push(v);
        }
    }
    Ok(format!("{callee}({})", rendered.join(", ")))
}

pub fn emit_c_cast(
    expr: &Expr,
    ty: &TypeExpr,
    ctx: &EmitContext,
    st: &CFnState<'_>,
    uses: &mut CUses,
) -> Result<String, EmitError> {
    let dst_base = ctx.resolve_base(ty);
    if matches!(dst_base, TypeExpr::Named(n) if n == "Decimal") {
        match expr {
            Expr::FloatLit(_, raw, _) => return c_decimal_lit(raw, false, uses),
            Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => {
                if let Expr::FloatLit(_, raw, _) = inner.as_ref() {
                    return c_decimal_lit(raw, true, uses);
                }
                if let Expr::IntLit(n, _) = inner.as_ref() {
                    return c_decimal_lit(&n.to_string(), true, uses);
                }
            }
            Expr::IntLit(n, _) => return c_decimal_lit(&n.to_string(), false, uses),
            _ => {}
        }
    }
    let dst_c = c_type(ty, ctx, uses)?;
    match classify_cast(expr, ty, ctx, &st.locals) {
        CastKind::Identity | CastKind::IntWiden { .. } | CastKind::FloatWiden => {
            return Ok(format!("({dst_c})({})", emit_c_expr(expr, None, ctx, st, uses)?));
        }
        CastKind::Unsupported => {}
    }
    let src_ty = c_infer_type(expr, ctx, &st.locals)
        .ok_or_else(|| unsupported(TARGET, format!("cast to `{ty}`")))?;
    let (TypeExpr::Named(sn), TypeExpr::Named(dn)) = (ctx.resolve_base(&src_ty), dst_base) else {
        return Err(unsupported(TARGET, format!("cast to `{ty}`")));
    };
    let inner = emit_c_expr(expr, Some(&src_ty), ctx, st, uses)?;
    match (IntWidth::from_type_name(sn), IntWidth::from_type_name(dn), sn.as_str(), dn.as_str()) {
        (Some(sw), Some(dw), _, _) => {
            uses.int_casts.insert((sw, dw));
            Ok(format!("sal_cast_{}_{}({inner})", c_width_suffix(sw), c_width_suffix(dw)))
        }
        (None, Some(dw), "Float32" | "Float64" | "Float", _) => {
            let is_f32 = sn == "Float32";
            uses.float_to_int.insert((is_f32, dw));
            let ftag = if is_f32 { "f32" } else { "f64" };
            Ok(format!("sal_{ftag}_to_{}({inner})", c_width_suffix(dw)))
        }
        (Some(_), None, _, "Float32" | "Float64" | "Float")
        | (None, None, "Float64" | "Float", "Float32") => Ok(format!("({dst_c})({inner})")),
        (Some(sw), None, _, "Decimal") => {
            uses.uses_decimal = true;
            if sw.is_signed() {
                Ok(format!("sal_dec_from_i64((int64_t)({inner}))"))
            } else {
                Ok(format!("sal_dec_from_u64((uint64_t)({inner}))"))
            }
        }
        (None, None, "Float32" | "Float64" | "Float", "Decimal") => {
            uses.uses_decimal = true;
            uses.uses_dec_from_f64 = true;
            Ok(format!("sal_dec_from_f64((double)({inner}))"))
        }
        (None, Some(dw), "Decimal", _) => {
            uses.uses_decimal = true;
            if dw == IntWidth::Int64 {
                Ok(format!("sal_dec_to_i64({inner})"))
            } else if dw == IntWidth::UInt64 {
                Ok(format!("sal_dec_to_u64({inner})"))
            } else if dw.is_signed() {
                uses.int_casts.insert((IntWidth::Int64, dw));
                Ok(format!("sal_cast_i64_{}(sal_dec_to_i64({inner}))", c_width_suffix(dw)))
            } else {
                uses.int_casts.insert((IntWidth::UInt64, dw));
                Ok(format!("sal_cast_u64_{}(sal_dec_to_u64({inner}))", c_width_suffix(dw)))
            }
        }
        (None, None, "Decimal", "Float32" | "Float64" | "Float") => {
            uses.uses_decimal = true;
            if dn == "Float32" {
                Ok(format!("((float)sal_dec_to_f64({inner}))"))
            } else {
                Ok(format!("sal_dec_to_f64({inner})"))
            }
        }
        _ => Err(unsupported(TARGET, format!("cast to `{ty}`"))),
    }
}

fn collect_type_deps<'a>(ty: &'a TypeExpr, out: &mut BTreeSet<&'a str>) {
    match ty {
        TypeExpr::Named(n) => { out.insert(n.as_str()); }
        TypeExpr::Array { elem, .. } => collect_type_deps(elem, out),
        TypeExpr::Generic { args, .. } => args.iter().for_each(|a| collect_type_deps(a, out)),
    }
}

fn c_item_type_deps(item: &Item) -> BTreeSet<&str> {
    let mut deps = BTreeSet::new();
    match item {
        Item::Unit(u) => collect_type_deps(&u.base, &mut deps),
        Item::Record(r) => r.fields.iter().for_each(|f| collect_type_deps(&f.ty, &mut deps)),
        Item::Choice(c) => {
            for v in &c.variants {
                v.fields.iter().for_each(|f| collect_type_deps(&f.ty, &mut deps));
            }
        }
        Item::Fn(_) | Item::ExternFn(_) | Item::Interface(_) => {}
    }
    deps
}

fn topo_visit_c_type<'a>(
    name: &'a str,
    by_name: &BTreeMap<&'a str, &'a Item>,
    state: &mut BTreeMap<&'a str, u8>,
    ordered: &mut Vec<&'a Item>,
) -> Result<(), EmitError> {
    state.insert(name, 1);
    if let Some(&item) = by_name.get(name) {
        for dep in c_item_type_deps(item) {
            if !by_name.contains_key(dep) { continue; }
            match state.get(dep).copied().unwrap_or(0) {
                1 => return Err(EmitError::Unsupported { target: TARGET, construct: "cyclic type".into() }),
                0 => topo_visit_c_type(dep, by_name, state, ordered)?,
                _ => {}
            }
        }
        state.insert(name, 2);
        ordered.push(item);
    }
    Ok(())
}

pub fn topo_sort_c_types(module: &Module) -> Result<Vec<&Item>, EmitError> {
    let mut by_name: BTreeMap<&str, &Item> = BTreeMap::new();
    let mut names: Vec<&str> = Vec::new();
    for item in &module.items {
        let name = match item {
            Item::Unit(u) => u.name.as_str(),
            Item::Record(r) => r.name.as_str(),
            Item::Choice(c) => c.name.as_str(),
            Item::Fn(_) | Item::ExternFn(_) | Item::Interface(_) => continue,
        };
        if by_name.insert(name, item).is_none() { names.push(name); }
    }
    let mut state: BTreeMap<&str, u8> = BTreeMap::new();
    let mut ordered = Vec::with_capacity(names.len());
    for name in names {
        if state.get(name).copied().unwrap_or(0) == 0 {
            topo_visit_c_type(name, &by_name, &mut state, &mut ordered)?;
        }
    }
    Ok(ordered)
}
