//! Frame-scoped `Decimal128` handle watermark/release analysis and IR helpers.

use super::builtins::BuiltinCache;
use super::lower::{FnLowerer, LowerEnv};
use super::{ClifScalar, JitError, JitType, unwrap_unit_type};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module as ClifModule;
use sal_core::ast::{Expr, FnDecl, Item, Module, ParamMode, Stmt, TypeExpr};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecFrameMode {
    Skip,
    ReleaseAll,
    KeepReturn,
}

fn type_contains_decimal(
    ty: &TypeExpr,
    env: &LowerEnv<'_>,
    visited: &mut BTreeSet<String>,
    opaque_only: bool,
) -> bool {
    match unwrap_unit_type(ty, env.units) {
        TypeExpr::Named(name) if name == "Decimal" => !opaque_only,
        TypeExpr::Named(name) => {
            if !visited.insert(name.clone()) {
                return false;
            }
            if let Some(rec) = env.record_decls.get(name) {
                return rec
                    .fields
                    .iter()
                    .any(|f| type_contains_decimal(&f.ty, env, visited, opaque_only));
            }
            if let Some(choice) = env.choice_decls.get(name) {
                return choice.variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|f| type_contains_decimal(&f.ty, env, visited, opaque_only))
                });
            }
            false
        }
        TypeExpr::Generic { name, args } if opaque_only && name == "Secret" => args
            .iter()
            .any(|arg| type_contains_decimal(arg, env, visited, true)),
        TypeExpr::Generic { args, .. } => args
            .iter()
            .any(|arg| type_contains_decimal(arg, env, visited, false)),
        TypeExpr::Array { elem, .. } => type_contains_decimal(elem, env, visited, opaque_only),
    }
}

pub fn type_may_contain_decimal(ty: &TypeExpr, env: &LowerEnv<'_>) -> bool {
    let mut visited = BTreeSet::new();
    type_contains_decimal(ty, env, &mut visited, false)
}

fn type_expr_mentions_decimal(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(name) => name == "Decimal",
        TypeExpr::Generic { args, .. } => args.iter().any(type_expr_mentions_decimal),
        TypeExpr::Array { elem, .. } => type_expr_mentions_decimal(elem),
    }
}

fn expr_mentions_decimal(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(_, _)
        | Expr::FloatLit(_, _, _)
        | Expr::BoolLit(_, _)
        | Expr::StrLit(_, _)
        | Expr::Var(_, _) => false,
        Expr::UnitWrap { expr, .. }
        | Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. } => expr_mentions_decimal(expr),
        Expr::Cast { expr, ty, .. } => {
            type_expr_mentions_decimal(ty) || expr_mentions_decimal(expr)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_mentions_decimal(lhs) || expr_mentions_decimal(rhs)
        }
        Expr::Call { callee, args, .. } => {
            callee.starts_with("decimal")
                || callee.starts_with("sal_rt_dec_")
                || args.iter().any(|a| expr_mentions_decimal(&a.expr))
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_mentions_decimal(receiver)
                || args.iter().any(|a| expr_mentions_decimal(&a.expr))
        }
        // @sace-calls stmts_mention_decimal
        Expr::If { cond, then_body, else_body, .. } => {
            expr_mentions_decimal(cond)
                || stmts_mention_decimal(then_body)
                || stmts_mention_decimal(else_body)
        }
        Expr::Match { scrutinee, arms, .. } => {
            expr_mentions_decimal(scrutinee) || arms.iter().any(|arm| stmts_mention_decimal(&arm.body))
        }
        Expr::ArrayLit { elements, .. } => elements.iter().any(expr_mentions_decimal),
    }
}

fn stmts_mention_decimal(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Let { ty, value, .. } => {
            ty.as_ref().is_some_and(type_expr_mentions_decimal) || expr_mentions_decimal(value)
        }
        Stmt::Assign { target, value, .. } => {
            expr_mentions_decimal(target) || expr_mentions_decimal(value)
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_mentions_decimal(cond)
                || stmts_mention_decimal(then_body)
                || stmts_mention_decimal(else_body)
        }
        Stmt::While { cond, body, .. } => {
            expr_mentions_decimal(cond) || stmts_mention_decimal(body)
        }
        Stmt::ForRange { start, end, body, .. } => {
            expr_mentions_decimal(start) || expr_mentions_decimal(end) || stmts_mention_decimal(body)
        }
        Stmt::Break(_) | Stmt::Continue(_) => false,
        Stmt::Match { scrutinee, arms, .. } => {
            expr_mentions_decimal(scrutinee)
                || arms.iter().any(|arm| stmts_mention_decimal(&arm.body))
        }
        Stmt::Return { value, .. } => value.as_ref().is_some_and(expr_mentions_decimal),
        Stmt::Expr { expr, .. } => expr_mentions_decimal(expr),
    })
}

pub fn module_uses_decimal(sal_mod: &Module) -> bool {
    sal_mod.items.iter().any(|item| match item {
        Item::Unit(u) => type_expr_mentions_decimal(&u.base),
        Item::Record(r) => r.fields.iter().any(|f| type_expr_mentions_decimal(&f.ty)),
        Item::Choice(c) => c
            .variants
            .iter()
            .any(|v| v.fields.iter().any(|f| type_expr_mentions_decimal(&f.ty))),
        Item::Fn(f) => {
            f.sig.params.iter().any(|p| type_expr_mentions_decimal(&p.ty))
                || type_expr_mentions_decimal(&f.sig.ret)
                || stmts_mention_decimal(&f.body)
                || f.contracts.iter().any(|c| match c {
                    sal_core::ast::ContractClause::Requires(e, _)
                    | sal_core::ast::ContractClause::Ensures(e, _) => expr_mentions_decimal(e),
                })
        }
        Item::ExternFn(sig) => {
            sig.name.starts_with("sal_rt_dec_")
                || sig.params.iter().any(|p| type_expr_mentions_decimal(&p.ty))
                || type_expr_mentions_decimal(&sig.ret)
        }
        Item::Interface(_) | Item::Test(_) => false,
    })
}

pub fn dec_frame_mode(f: &FnDecl, ret_ty: &JitType, env: &LowerEnv<'_>) -> DecFrameMode {
    if !env.module_uses_decimal {
        return DecFrameMode::Skip;
    }
    let opaque_edit = f.sig.params.iter().any(|p| {
        p.mode == ParamMode::Edit && type_contains_decimal(&p.ty, env, &mut BTreeSet::new(), true)
    });
    if opaque_edit || type_contains_decimal(&f.sig.ret, env, &mut BTreeSet::new(), true) {
        return DecFrameMode::Skip;
    }
    if *ret_ty == JitType::Scalar(ClifScalar::Decimal) {
        return DecFrameMode::KeepReturn;
    }
    DecFrameMode::ReleaseAll
}

pub fn emit_dec_mark<M: ClifModule>(
    fn_name: &str,
    mode: DecFrameMode,
    builder: &mut FunctionBuilder<'_>,
    jit_module: &mut M,
    builtins: &mut BuiltinCache,
) -> Result<Option<Value>, JitError> {
    if mode == DecFrameMode::Skip {
        return Ok(None);
    }
    let mark = builtins.call_rt_i64(fn_name, "sal_rt_dec_mark", &[], builder, jit_module)?;
    Ok(Some(mark))
}

pub fn emit_dec_release<M: ClifModule>(
    lowerer: &mut FnLowerer<'_, '_, '_, M>,
    ret_val: Option<Value>,
) -> Result<(), JitError> {
    let Some(mark_val) = lowerer.dec_mark else {
        return Ok(());
    };
    let mut keep_slots: Vec<(Value, JitType)> = lowerer
        .edit_dec_params
        .clone()
        .into_iter()
        .map(|(var, ty)| (lowerer.builder.use_var(var), ty))
        .collect();
    if let (Some(_), Some(sret)) = (ret_val, lowerer.sret_ptr) {
        keep_slots.push((sret, lowerer.ret_ty.clone()));
    }
    for (addr, agg_ty) in keep_slots {
        emit_keep_agg_decimals(lowerer, addr, 0, &agg_ty)?;
    }
    let keep_val = match (lowerer.dec_mode, ret_val) {
        (DecFrameMode::KeepReturn, Some(val)) => val,
        _ => lowerer.builder.ins().iconst(types::I64, -1),
    };
    let _ = lowerer.builtins.call_rt_i64(
        lowerer.fn_name,
        "sal_rt_dec_release_from",
        &[mark_val, keep_val],
        lowerer.builder,
        lowerer.jit_module,
    )?;
    Ok(())
}

fn jit_type_contains_decimal(
    ty: &JitType,
    env: &LowerEnv<'_>,
    visited: &mut BTreeSet<(bool, String)>,
) -> bool {
    match ty {
        JitType::Scalar(ClifScalar::Decimal) => true,
        JitType::Scalar(_) => false,
        JitType::Array(elem, _) => jit_type_contains_decimal(elem, env, visited),
        JitType::Record(rec_name) => {
            if !visited.insert((false, rec_name.clone())) {
                return false;
            }
            env.records.get(rec_name).is_some_and(|l| {
                l.field_offsets
                    .values()
                    .any(|f| jit_type_contains_decimal(&f.kind, env, visited))
            })
        }
        JitType::Choice(choice_name) => {
            if !visited.insert((true, choice_name.clone())) {
                return false;
            }
            env.choices.get(choice_name).is_some_and(|l| {
                l.variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|f| jit_type_contains_decimal(&f.kind, env, visited))
                })
            })
        }
    }
}

pub fn emit_keep_agg_decimals<M: ClifModule>(
    lowerer: &mut FnLowerer<'_, '_, '_, M>,
    base: Value,
    base_off: i32,
    ty: &JitType,
) -> Result<(), JitError> {
    match ty {
        JitType::Scalar(ClifScalar::Decimal) => {
            let h = lowerer
                .builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), base, base_off);
            let _ = lowerer.builtins.call_rt_i64(
                lowerer.fn_name,
                "sal_rt_dec_keep",
                &[h],
                lowerer.builder,
                lowerer.jit_module,
            )?;
            Ok(())
        }
        JitType::Scalar(_) => Ok(()),
        JitType::Array(elem, len) => {
            if !jit_type_contains_decimal(elem, lowerer.env, &mut BTreeSet::new()) {
                return Ok(());
            }
            let stride = lowerer.agg_size(elem);
            for idx in 0..*len {
                let Some(off) = idx.checked_mul(stride).and_then(|o| i32::try_from(o).ok()).and_then(|o| base_off.checked_add(o)) else {
                    return lowerer.err("decimal array element offset overflow");
                };
                emit_keep_agg_decimals(lowerer, base, off, elem)?;
            }
            Ok(())
        }
        JitType::Record(rec_name) => {
            if !jit_type_contains_decimal(ty, lowerer.env, &mut BTreeSet::new()) {
                return Ok(());
            }
            let fields: Vec<(i32, JitType)> = lowerer
                .env
                .records
                .get(rec_name)
                .map(|l| {
                    l.field_offsets
                        .values()
                        .filter(|f| {
                            jit_type_contains_decimal(&f.kind, lowerer.env, &mut BTreeSet::new())
                        })
                        .map(|f| (f.offset, f.kind.clone()))
                        .collect()
                })
                .unwrap_or_default();
            for (field_off, field_kind) in fields {
                let Some(off) = base_off.checked_add(field_off) else {
                    return lowerer.err("decimal record field offset overflow");
                };
                emit_keep_agg_decimals(lowerer, base, off, &field_kind)?;
            }
            Ok(())
        }
        JitType::Choice(choice_name) => {
            if !jit_type_contains_decimal(ty, lowerer.env, &mut BTreeSet::new()) {
                return Ok(());
            }
            let vars: Vec<(i64, Vec<(i32, JitType)>)> = lowerer
                .env
                .choices
                .get(choice_name)
                .map(|l| {
                    l.variants
                        .iter()
                        .filter_map(|v| {
                            let fields: Vec<(i32, JitType)> = v
                                .fields
                                .iter()
                                .filter(|f| {
                                    jit_type_contains_decimal(
                                        &f.kind,
                                        lowerer.env,
                                        &mut BTreeSet::new(),
                                    )
                                })
                                .map(|f| (f.offset, f.kind.clone()))
                                .collect();
                            (!fields.is_empty()).then_some((v.tag, fields))
                        })
                        .collect()
                })
                .unwrap_or_default();
            if !vars.is_empty() {
                let tag = lowerer
                    .builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), base, base_off);
                for (vtag, fields) in vars {
                    let keep_blk = lowerer.builder.create_block();
                    let next_blk = lowerer.builder.create_block();
                    let cmp = lowerer.builder.ins().icmp_imm_s(IntCC::Equal, tag, vtag);
                    lowerer.builder.ins().brif(cmp, keep_blk, &[], next_blk, &[]);
                    lowerer.builder.switch_to_block(keep_blk);
                    lowerer.builder.seal_block(keep_blk);
                    for (field_off, field_kind) in fields {
                        let Some(off) = base_off.checked_add(field_off) else {
                            return lowerer.err("decimal variant field offset overflow");
                        };
                        emit_keep_agg_decimals(lowerer, base, off, &field_kind)?;
                    }
                    lowerer.builder.ins().jump(next_blk, &[]);
                    lowerer.builder.switch_to_block(next_blk);
                    lowerer.builder.seal_block(next_blk);
                }
            }
            Ok(())
        }
    }
}
