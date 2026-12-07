//! Frame-scoped `Decimal128` watermark/keep/release cleanup for AOT functions and nested aggregates.

use super::AotError;
use super::layout::{AggregateLayouts, AotTypeKind};
use super::lower::{AotContext, ObjectFnLowerer};
use crate::jit::{ClifScalar, scalar_of_type_expr, unwrap_unit_type};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use sal_core::ast::{Expr, FnSig, Item, Module, ParamMode, Stmt, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AotDecMode {
    Skip,
    ReleaseAll,
    KeepReturn,
}

fn type_has_dec_name(ty: &TypeExpr) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            TypeExpr::Named(name) if name == "Decimal" => return true,
            TypeExpr::Named(_) => {}
            TypeExpr::Generic { args, .. } => stack.extend(args.iter()),
            TypeExpr::Array { elem, .. } => stack.push(elem),
        }
    }
    false
}

fn body_uses_decimal(root_stmts: &[Stmt]) -> bool {
    let mut stmts: Vec<&Stmt> = root_stmts.iter().collect();
    let mut exprs: Vec<&Expr> = Vec::new();
    while let Some(stmt) = stmts.pop() {
        match stmt {
            Stmt::Let { ty, value, .. } => {
                if ty.as_ref().is_some_and(type_has_dec_name) {
                    return true;
                }
                exprs.push(value);
            }
            Stmt::Assign { target, value, .. } => {
                exprs.push(target);
                exprs.push(value);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                exprs.push(cond);
                stmts.extend(then_body.iter());
                stmts.extend(else_body.iter());
            }
            Stmt::While { cond, body, .. } => {
                exprs.push(cond);
                stmts.extend(body.iter());
            }
            Stmt::Match { scrutinee, arms, .. } => {
                exprs.push(scrutinee);
                for arm in arms {
                    stmts.extend(arm.body.iter());
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    exprs.push(v);
                }
            }
            Stmt::Expr { expr, .. } => exprs.push(expr),
        }
        while let Some(expr) = exprs.pop() {
            match expr {
                Expr::Cast { expr, ty, .. } => {
                    if type_has_dec_name(ty) {
                        return true;
                    }
                    exprs.push(expr);
                }
                Expr::Call { callee, args, .. } => {
                    if callee.starts_with("decimal") || callee.starts_with("sal_rt_dec_") {
                        return true;
                    }
                    exprs.extend(args.iter().map(|a| &a.expr));
                }
                Expr::MethodCall { receiver, args, .. } => {
                    exprs.push(receiver);
                    exprs.extend(args.iter().map(|a| &a.expr));
                }
                Expr::Binary { lhs, rhs, .. } => {
                    exprs.push(lhs);
                    exprs.push(rhs);
                }
                Expr::UnitWrap { expr, .. }
                | Expr::Unary { expr, .. }
                | Expr::FieldAccess { base: expr, .. }
                | Expr::Old { expr, .. }
                | Expr::Try { expr, .. } => exprs.push(expr),
                Expr::IntLit(_, _)
                | Expr::FloatLit(_, _, _)
                | Expr::BoolLit(_, _)
                | Expr::StrLit(_, _)
                | Expr::Var(_, _) => {}
            }
        }
    }
    false
}

pub fn aot_module_uses_decimal(
    sal_mod: &Module,
    layouts: &AggregateLayouts,
    units: &BTreeMap<String, TypeExpr>,
) -> bool {
    if units
        .values()
        .any(|u| scalar_of_type_expr(u, units) == ClifScalar::Decimal)
    {
        return true;
    }
    if layouts
        .records
        .values()
        .any(|r| r.fields.iter().any(|f| f.kind == AotTypeKind::Scalar(ClifScalar::Decimal)))
    {
        return true;
    }
    if layouts.choices.values().any(|c| {
        c.variants.iter().any(|v| {
            v.fields
                .iter()
                .any(|f| f.kind == AotTypeKind::Scalar(ClifScalar::Decimal))
        })
    }) {
        return true;
    }
    sal_mod.items.iter().any(|item| match item {
        Item::Fn(f) => {
            f.sig.params.iter().any(|p| type_has_dec_name(&p.ty))
                || type_has_dec_name(&f.sig.ret)
                || body_uses_decimal(&f.body)
        }
        Item::ExternFn(sig) => {
            sig.name.starts_with("sal_rt_dec_")
                || sig.params.iter().any(|p| type_has_dec_name(&p.ty))
                || type_has_dec_name(&sig.ret)
        }
        Item::Unit(_) | Item::Record(_) | Item::Choice(_) | Item::Interface(_) => false,
    })
}

fn kind_has_dec_walk(
    kind: &AotTypeKind,
    ctx: &AotContext<'_>,
    visited: &mut BTreeSet<String>,
) -> bool {
    match kind {
        AotTypeKind::Scalar(ClifScalar::Decimal) => true,
        AotTypeKind::Scalar(_) => false,
        AotTypeKind::Record(name) => {
            if !visited.insert(format!("r:{name}")) {
                return false;
            }
            ctx.records
                .get(name)
                .is_some_and(|m| m.fields.iter().any(|f| kind_has_dec_walk(&f.kind, ctx, visited)))
        }
        AotTypeKind::Choice(name) => {
            if !visited.insert(format!("c:{name}")) {
                return false;
            }
            ctx.choices.get(name).is_some_and(|c| {
                c.variants
                    .iter()
                    .any(|v| v.fields.iter().any(|f| kind_has_dec_walk(&f.kind, ctx, visited)))
            })
        }
    }
}

pub fn aot_kind_has_decimal(kind: &AotTypeKind, ctx: &AotContext<'_>) -> bool {
    let mut visited = BTreeSet::new();
    kind_has_dec_walk(kind, ctx, &mut visited)
}

fn opaque_dec_walk(
    ty: &TypeExpr,
    ctx: &AotContext<'_>,
    visited: &mut BTreeSet<String>,
    inside_opaque: bool,
) -> bool {
    match unwrap_unit_type(ty, ctx.units) {
        TypeExpr::Named(name) if name == "Decimal" => inside_opaque,
        TypeExpr::Named(name) => {
            if !visited.insert(format!("{inside_opaque}:{name}")) {
                return false;
            }
            if let Some(rec) = ctx.records.get(name) {
                return rec
                    .decl
                    .fields
                    .iter()
                    .any(|f| opaque_dec_walk(&f.ty, ctx, visited, inside_opaque));
            }
            if let Some(choice) = ctx.choices.get(name) {
                return choice.decl.variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|f| opaque_dec_walk(&f.ty, ctx, visited, inside_opaque))
                });
            }
            false
        }
        TypeExpr::Generic { name, args } if !inside_opaque && name == "Secret" => {
            args.iter().any(|a| opaque_dec_walk(a, ctx, visited, false))
        }
        TypeExpr::Generic { args, .. } => {
            args.iter().any(|a| opaque_dec_walk(a, ctx, visited, true))
        }
        TypeExpr::Array { elem, .. } => opaque_dec_walk(elem, ctx, visited, true),
    }
}

pub fn compute_dec_mode(sig: &FnSig, ret_kind: &AotTypeKind, ctx: &AotContext<'_>) -> AotDecMode {
    if !ctx.module_uses_decimal {
        return AotDecMode::Skip;
    }
    let has_opaque = |ty: &TypeExpr| opaque_dec_walk(ty, ctx, &mut BTreeSet::new(), false);
    let opaque_edit = sig
        .params
        .iter()
        .any(|p| p.mode == ParamMode::Edit && has_opaque(&p.ty));
    if opaque_edit || has_opaque(&sig.ret) {
        return AotDecMode::Skip;
    }
    if *ret_kind == AotTypeKind::Scalar(ClifScalar::Decimal) {
        return AotDecMode::KeepReturn;
    }
    AotDecMode::ReleaseAll
}

impl<'a, 'b, 'c> ObjectFnLowerer<'a, 'b, 'c> {
    pub fn emit_dec_frame_mark(&mut self) -> Result<Option<Value>, AotError> {
        if self.dec_mode == AotDecMode::Skip {
            return Ok(None);
        }
        let mark = self.call_rt_i64("sal_rt_dec_mark", &[])?;
        Ok(Some(mark))
    }

    pub fn emit_keep_agg_decimals(
        &mut self,
        addr: Value,
        base_off: i32,
        kind: &AotTypeKind,
    ) -> Result<(), AotError> {
        if !aot_kind_has_decimal(kind, self.ctx) {
            return Ok(());
        }
        match kind {
            AotTypeKind::Scalar(ClifScalar::Decimal) => {
                let h = self
                    .builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), addr, base_off);
                let _ = self.call_rt_i64("sal_rt_dec_keep", &[h])?;
                Ok(())
            }
            AotTypeKind::Scalar(_) => Ok(()),
            AotTypeKind::Record(rec_name) => {
                let fields = self
                    .ctx
                    .records
                    .get(rec_name)
                    .map(|m| m.fields.clone())
                    .unwrap_or_default();
                for f in fields {
                    if !aot_kind_has_decimal(&f.kind, self.ctx) {
                        continue;
                    }
                    let Some(off) = base_off.checked_add(f.offset) else {
                        return self.fail("decimal keep offset overflow");
                    };
                    self.emit_keep_agg_decimals(addr, off, &f.kind)?;
                }
                Ok(())
            }
            AotTypeKind::Choice(choice_name) => {
                let variants = self
                    .ctx
                    .choices
                    .get(choice_name)
                    .map(|c| c.variants.clone())
                    .unwrap_or_default();
                let dec_variants: Vec<_> = variants
                    .into_iter()
                    .filter(|v| v.fields.iter().any(|f| aot_kind_has_decimal(&f.kind, self.ctx)))
                    .collect();
                if dec_variants.is_empty() {
                    return Ok(());
                }
                let tag = self
                    .builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), addr, base_off);
                for v in dec_variants {
                    let keep_blk = self.builder.create_block();
                    let next_blk = self.builder.create_block();
                    let cmp = self.builder.ins().icmp_imm_s(IntCC::Equal, tag, v.tag);
                    self.builder.ins().brif(cmp, keep_blk, &[], next_blk, &[]);
                    self.builder.switch_to_block(keep_blk);
                    self.builder.seal_block(keep_blk);
                    for f in &v.fields {
                        if !aot_kind_has_decimal(&f.kind, self.ctx) {
                            continue;
                        }
                        let Some(off) = base_off.checked_add(f.offset) else {
                            return self.fail("choice decimal keep offset overflow");
                        };
                        self.emit_keep_agg_decimals(addr, off, &f.kind)?;
                    }
                    self.builder.ins().jump(next_blk, &[]);
                    self.builder.switch_to_block(next_blk);
                    self.builder.seal_block(next_blk);
                }
                Ok(())
            }
        }
    }

    pub fn emit_dec_frame_release(&mut self, ret_val: Option<Value>) -> Result<(), AotError> {
        let Some(mark_val) = self.dec_mark else {
            return Ok(());
        };
        let edit_params = self.edit_dec_params.clone();
        for (var, kind) in edit_params {
            let ptr = self.builder.use_var(var);
            self.emit_keep_agg_decimals(ptr, 0, &kind)?;
        }
        if let Some(sret) = self.sret_val {
            let rk = self.ret_kind.clone();
            self.emit_keep_agg_decimals(sret, 0, &rk)?;
        }
        let keep_val = match (self.dec_mode, ret_val) {
            (AotDecMode::KeepReturn, Some(val)) => val,
            _ => self.builder.ins().iconst(types::I64, -1),
        };
        let _ = self.call_rt_i64("sal_rt_dec_release_from", &[mark_val, keep_val])?;
        Ok(())
    }
}
