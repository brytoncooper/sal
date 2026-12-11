use super::EmitError;
use super::p111_walk::is_loose;
use sal_core::ast::{
    BinOp, CallArg, ChoiceDecl, ChoiceVariant, Expr, Field, FnSig, Item, ParamMode, RecordDecl,
    TypeExpr, UnaryOp,
};
use sal_core::builtins::lookup_builtin;
use sal_core::numeric::{Decimal128, IntWidth};
use std::collections::{BTreeMap, BTreeSet};

pub fn unsupported(target: &'static str, construct: impl Into<String>) -> EmitError {
    EmitError::Unsupported {
        target,
        construct: construct.into(),
    }
}

pub struct EmitContext {
    pub units: BTreeMap<String, TypeExpr>,
    pub records: BTreeMap<String, RecordDecl>,
    pub choices: BTreeMap<String, ChoiceDecl>,
    pub functions: BTreeMap<String, FnSig>,
    pub variants: BTreeMap<String, String>,
}

impl EmitContext {
    pub fn from_module(items: &[&Item]) -> Self {
        let mut ctx = Self {
            units: BTreeMap::new(),
            records: BTreeMap::new(),
            choices: BTreeMap::new(),
            functions: BTreeMap::new(),
            variants: BTreeMap::new(),
        };
        for &item in items {
            match item {
                Item::Unit(u) => {
                    ctx.units.insert(u.name.clone(), u.base.clone());
                }
                Item::Record(r) => {
                    ctx.records.insert(r.name.clone(), r.clone());
                }
                Item::Choice(ch) => {
                    for v in &ch.variants {
                        ctx.variants.insert(v.name.clone(), ch.name.clone());
                    }
                    ctx.choices.insert(ch.name.clone(), ch.clone());
                }
                Item::Fn(f) => {
                    ctx.functions.insert(f.sig.name.clone(), f.sig.clone());
                }
                Item::ExternFn(sig) => {
                    ctx.functions.insert(sig.name.clone(), sig.clone());
                }
                Item::Interface(_) | Item::Test(_) => {}
            }
        }
        ctx
    }

    pub fn resolve_base<'a>(&'a self, ty: &'a TypeExpr) -> &'a TypeExpr {
        let mut cur = ty;
        let mut visited: BTreeSet<&str> = BTreeSet::new();
        while let TypeExpr::Named(n) = cur {
            if !visited.insert(n.as_str()) {
                break;
            }
            if let Some(base) = self.units.get(n) {
                cur = base;
            } else {
                break;
            }
        }
        cur
    }

    pub fn is_record_type(&self, ty: &TypeExpr) -> bool {
        matches!(self.resolve_base(ty), TypeExpr::Named(n) if self.records.contains_key(n))
    }

    pub fn is_decimal(&self, ty: &TypeExpr) -> bool {
        matches!(self.resolve_base(ty), TypeExpr::Named(n) if n == "Decimal")
    }

    pub fn is_float32(&self, ty: &TypeExpr) -> bool {
        matches!(self.resolve_base(ty), TypeExpr::Named(n) if n == "Float32")
    }

    pub fn int_width(&self, ty: &TypeExpr) -> Option<IntWidth> {
        match self.resolve_base(ty) {
            TypeExpr::Named(n) => IntWidth::from_type_name(n),
            _ => None,
        }
    }

    pub fn infer_expr_type(
        &self,
        expr: &Expr,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        match expr {
            Expr::IntLit(_, _) => Some(TypeExpr::named("Int")),
            Expr::FloatLit(_, _, _) => Some(TypeExpr::named("Float")),
            Expr::BoolLit(_, _) => Some(TypeExpr::named("Bool")),
            Expr::StrLit(_, _) => Some(TypeExpr::named("String")),
            Expr::Var(v, _) => locals
                .get(v)
                .cloned()
                .or_else(|| self.variants.get(v).map(|c| TypeExpr::named(c.clone()))),
            Expr::UnitWrap { unit, .. } => Some(TypeExpr::named(unit.clone())),
            Expr::Cast { ty, .. } => Some(ty.clone()),
            Expr::Unary {
                op: UnaryOp::Not, ..
            } => Some(TypeExpr::named("Bool")),
            Expr::Unary {
                op: UnaryOp::Neg | UnaryOp::BitNot,
                expr,
                ..
            } => self.infer_expr_type(expr, locals),
            Expr::Binary { op, lhs, rhs, .. } => match op {
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or => Some(TypeExpr::named("Bool")),
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
                | BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                    if lhs.is_untyped_numeric() && !rhs.is_untyped_numeric() {
                        self.infer_expr_type(rhs, locals)
                    } else {
                        self.infer_expr_type(lhs, locals)
                    }
                }
            },
            Expr::FieldAccess { base, field, .. } => {
                let base_ty = self.infer_expr_type(base, locals)?;
                let TypeExpr::Named(rec_name) = self.resolve_base(&base_ty) else {
                    return None;
                };
                let rec = self.records.get(rec_name)?;
                rec.fields
                    .iter()
                    .find(|f| f.name == *field)
                    .map(|f| f.ty.clone())
            }
            Expr::Call { callee, args, .. } => self.infer_call_type(callee, args, locals),
            Expr::MethodCall { .. } | Expr::Old { .. } | Expr::Try { .. } => None,
            // @sace-calls infer_array_lit
            Expr::ArrayLit { elements, .. } => self.infer_array_lit(elements, locals),
            Expr::If { .. } | Expr::Match { .. } => None,
        }
    }

    pub fn infer_call_type(
        &self,
        callee: &str,
        args: &[CallArg],
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        // @sace-calls infer_p111_call
        if let Some(ty) = self.infer_p111_call(callee, args, locals) {
            return Some(ty);
        }
        if callee == "arrayLength" && args.len() == 1 {
            return Some(TypeExpr::named("Int"));
        }
        if callee == "arrayGet" && args.len() == 2 {
            let arr_ty = self.infer_expr_type(&args[0].expr, locals)?;
            if let TypeExpr::Array { elem, .. } = self.resolve_base(&arr_ty) {
                return Some((**elem).clone());
            }
            return None;
        }
        if let Some(spec) = lookup_builtin(callee) {
            return Some(TypeExpr::named(spec.ret));
        }
        if self.records.contains_key(callee) {
            return Some(TypeExpr::named(callee));
        }
        if let Some(sig) = self.functions.get(callee) {
            return Some(sig.ret.clone());
        }
        self.variants
            .get(callee)
            .map(|c| TypeExpr::named(c.clone()))
    }

    pub fn binary_operand_type(
        &self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        let is_arith = matches!(
            op,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
        ) || op.is_bitwise();
        if !is_loose(lhs) {
            self.infer_expr_type(lhs, locals)
        } else if !is_loose(rhs) {
            self.infer_expr_type(rhs, locals)
        } else if is_arith {
            expected
                .cloned()
                .or_else(|| self.infer_expr_type(lhs, locals))
        } else {
            self.infer_expr_type(lhs, locals)
        }
    }

    pub fn resolve_variant_pattern<'a>(
        &'a self,
        scr_ty: &TypeExpr,
        name: &str,
        target: &'static str,
    ) -> Result<(&'a ChoiceDecl, &'a ChoiceVariant), EmitError> {
        let TypeExpr::Named(cname) = self.resolve_base(scr_ty) else {
            return Err(unsupported(
                target,
                format!("variant pattern `{name}` on non-choice"),
            ));
        };
        let ch = self
            .choices
            .get(cname)
            .ok_or_else(|| unsupported(target, format!("unknown choice `{cname}`")))?;
        let variant = ch
            .variants
            .iter()
            .find(|v| v.name == name)
            .ok_or_else(|| unsupported(target, format!("unknown variant `{name}`")))?;
        Ok((ch, variant))
    }
}

pub fn choice_has_payload(ch: &ChoiceDecl) -> bool {
    ch.variants.iter().any(|v| !v.fields.is_empty())
}

pub fn parse_decimal_lit(
    raw: &str,
    neg: bool,
    target: &'static str,
) -> Result<Decimal128, EmitError> {
    let text = if neg {
        format!("-{raw}")
    } else {
        raw.to_string()
    };
    Decimal128::parse_str(&text)
        .map_err(|_| unsupported(target, format!("invalid Decimal literal `{text}`")))
}

pub fn try_parse_decimal_expr(
    expr: &Expr,
    target: &'static str,
) -> Result<Option<Decimal128>, EmitError> {
    match expr {
        Expr::FloatLit(_, raw, _) => parse_decimal_lit(raw, false, target).map(Some),
        Expr::IntLit(n, _) => parse_decimal_lit(&n.to_string(), false, target).map(Some),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
            ..
        } => match inner.as_ref() {
            Expr::FloatLit(_, raw, _) => parse_decimal_lit(raw, true, target).map(Some),
            Expr::IntLit(n, _) => parse_decimal_lit(&n.to_string(), true, target).map(Some),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

pub fn format_f32_lit(raw: &str, suffix: &str) -> String {
    if raw.contains('.') || raw.contains('e') || raw.contains('E') {
        format!("{raw}{suffix}")
    } else {
        format!("{raw}.0{suffix}")
    }
}

pub fn resolve_ctor_field<'a>(
    arg: &CallArg,
    idx: usize,
    fields: &'a [Field],
) -> Option<&'a Field> {
    match &arg.name {
        Some(n) => fields.iter().find(|f| f.name == *n),
        None => fields.get(idx),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CastKind {
    Identity,
    IntWiden { src: IntWidth, dst: IntWidth },
    FloatWiden,
    Unsupported,
}

pub fn canonical_numeric_name(name: &str) -> &str {
    match name {
        "Int" => "Int64",
        "Float" => "Float64",
        other => other,
    }
}

pub fn const_int_literal(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::IntLit(n, _) => Some(*n),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
            ..
        } => {
            if let Expr::IntLit(n, _) = inner.as_ref() {
                n.checked_neg()
            } else {
                None
            }
        }
        _ => None,
    }
}

pub fn classify_cast(
    expr: &Expr,
    dst: &TypeExpr,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> CastKind {
    let dst_base = ctx.resolve_base(dst);
    let TypeExpr::Named(dst_name) = dst_base else {
        return CastKind::Unsupported;
    };
    if let Some(n) = const_int_literal(expr)
        && let Some(dst_w) = IntWidth::from_type_name(dst_name)
    {
        return if dst_w.in_range(n) {
            CastKind::Identity
        } else {
            CastKind::Unsupported
        };
    }
    let Some(src_ty) = ctx.infer_expr_type(expr, locals) else {
        return CastKind::Unsupported;
    };
    let src_base = ctx.resolve_base(&src_ty);
    if src_base == dst_base {
        return CastKind::Identity;
    }
    let TypeExpr::Named(src_name) = src_base else {
        return CastKind::Unsupported;
    };
    let s = canonical_numeric_name(src_name);
    let d = canonical_numeric_name(dst_name);
    if s == d {
        return CastKind::Identity;
    }
    if let (Some(sw), Some(dw)) = (IntWidth::from_type_name(s), IntWidth::from_type_name(d)) {
        return if IntWidth::can_widen(sw, dw) {
            CastKind::IntWiden { src: sw, dst: dw }
        } else {
            CastKind::Unsupported
        };
    }
    if s == "Float32" && d == "Float64" {
        return CastKind::FloatWiden;
    }
    CastKind::Unsupported
}

/// Field-path MVS aliasing between the arguments of one call (mirrors `sal-core`'s checker):
/// two places conflict iff one segment path is a prefix of the other and at least one is
/// `edit` / `take`; `take` always moves the whole root variable.
pub fn check_call_aliasing(args: &[CallArg], target: &'static str) -> Result<(), EmitError> {
    let mut seen: Vec<(Vec<&str>, ParamMode)> = Vec::with_capacity(args.len());
    for arg in args {
        let Some(mut path) = arg.expr.place_path() else { continue };
        if arg.mode == ParamMode::Take {
            path.truncate(1);
        }
        let clash = seen.iter().any(|(prev, mode)| {
            prev.iter().zip(&path).all(|(a, b)| a == b) && (*mode != ParamMode::Read || arg.mode != ParamMode::Read)
        });
        if clash {
            return Err(unsupported(target, format!("aliased `edit` argument `{}`", path.join("."))));
        }
        seen.push((path, arg.mode));
    }
    Ok(())
}

pub fn check_choice_no_payload(ch: &ChoiceDecl, target: &'static str) -> Result<(), EmitError> {
    if choice_has_payload(ch) {
        return Err(unsupported(
            target,
            format!("choice `{}` with payload fields", ch.name),
        ));
    }
    Ok(())
}

pub fn ty_uses_decimal(ty: &TypeExpr, ctx: &EmitContext) -> bool {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => n == "Decimal",
        TypeExpr::Generic { args, .. } => args.iter().any(|a| ty_uses_decimal(a, ctx)),
        TypeExpr::Array { elem, .. } => ty_uses_decimal(elem, ctx),
    }
}

pub fn module_uses_decimal(items: &[&Item], ctx: &EmitContext) -> bool {
    items.iter().copied().any(|item| match item {
        Item::Unit(u) => ty_uses_decimal(&u.base, ctx),
        Item::Record(r) => r.fields.iter().any(|f| ty_uses_decimal(&f.ty, ctx)),
        Item::Choice(c) => c
            .variants
            .iter()
            .any(|v| v.fields.iter().any(|f| ty_uses_decimal(&f.ty, ctx))),
        Item::Fn(f) => {
            ty_uses_decimal(&f.sig.ret, ctx)
                || f.sig.params.iter().any(|p| ty_uses_decimal(&p.ty, ctx))
        }
        Item::ExternFn(s) => {
            ty_uses_decimal(&s.ret, ctx) || s.params.iter().any(|p| ty_uses_decimal(&p.ty, ctx))
        }
        Item::Interface(_) | Item::Test(_) => false,
    })
}

pub fn escape_quoted_str(s: &str, mut extra: impl FnMut(&mut String, char) -> bool) -> String {
    const ESC: [(char, &str); 5] = [('\\', "\\\\"), ('"', "\\\""), ('\n', "\\n"), ('\r', "\\r"), ('\t', "\\t")];
    let mut out = String::from('"');
    for ch in s.chars() {
        if let Some((_, e)) = ESC.iter().find(|(k, _)| *k == ch) { out.push_str(e); }
        else if !extra(&mut out, ch) { out.push(ch); }
    }
    out.push('"'); out
}
