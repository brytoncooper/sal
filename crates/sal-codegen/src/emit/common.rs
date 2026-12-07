use super::EmitError;
use sal_core::ast::{
    BinOp, CallArg, ChoiceDecl, Expr, FnSig, Item, Module, ParamMode, RecordDecl, TypeExpr,
    UnaryOp,
};
use sal_core::numeric::IntWidth;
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
    pub fn from_module(module: &Module) -> Self {
        let mut ctx = Self {
            units: BTreeMap::new(),
            records: BTreeMap::new(),
            choices: BTreeMap::new(),
            functions: BTreeMap::new(),
            variants: BTreeMap::new(),
        };
        for item in &module.items {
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
                Item::Interface(_) => {}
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
                op: UnaryOp::Neg,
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
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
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
        }
    }

    pub fn infer_call_type(
        &self,
        callee: &str,
        args: &[CallArg],
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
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

pub fn check_call_aliasing(args: &[CallArg], target: &'static str) -> Result<(), EmitError> {
    let mut edited: BTreeSet<&str> = BTreeSet::new();
    let mut read_or_taken: BTreeSet<&str> = BTreeSet::new();
    for arg in args {
        let Some(root) = arg.expr.root_var() else {
            continue;
        };
        if arg.mode == ParamMode::Edit {
            if !edited.insert(root) || read_or_taken.contains(root) {
                return Err(unsupported(
                    target,
                    format!("aliased `edit` argument `{root}`"),
                ));
            }
        } else {
            if edited.contains(root) {
                return Err(unsupported(
                    target,
                    format!("aliased `edit` argument `{root}`"),
                ));
            }
            read_or_taken.insert(root);
        }
    }
    Ok(())
}

pub fn check_choice_no_payload(ch: &ChoiceDecl, target: &'static str) -> Result<(), EmitError> {
    if ch.variants.iter().any(|v| !v.fields.is_empty()) {
        return Err(unsupported(
            target,
            format!("choice `{}` with payload fields", ch.name),
        ));
    }
    Ok(())
}

pub fn check_not_must(r: &RecordDecl, target: &'static str) -> Result<(), EmitError> {
    if r.is_must {
        return Err(unsupported(target, format!("must record `{}`", r.name)));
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

pub fn module_uses_decimal(module: &Module, ctx: &EmitContext) -> bool {
    module.items.iter().any(|item| match item {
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
        Item::ExternFn(sig) => {
            ty_uses_decimal(&sig.ret, ctx) || sig.params.iter().any(|p| ty_uses_decimal(&p.ty, ctx))
        }
        Item::Interface(_) => false,
    })
}
