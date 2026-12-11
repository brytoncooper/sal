//! Structural and type verifier for `SAL-MIR`.
//!
//! Runs automatically after AST lowering and after MIR optimization so every backend
//! receives a well-formed, scope-safe, type-consistent module.

use super::{
    MirArg, MirError, MirExpr, MirExprKind, MirField, MirFunction, MirModule, MirPattern,
    MirPlace, MirStmt, MirType, ScalarRepr,
};
use sal_core::ast::{BinOp, ParamMode, UnaryOp};
use sal_core::builtins::BUILTIN_SPECS;
use std::collections::{BTreeMap, BTreeSet};

fn verr(scope: &str, msg: impl Into<String>) -> MirError {
    MirError::Verify { scope: scope.to_string(), message: msg.into() }
}

// @sace-calls verr
fn verify_type(module: &MirModule, ty: &MirType, scope: &str) -> Result<(), MirError> {
    match ty {
        MirType::Record(n) if !module.records.contains_key(n) => Err(verr(scope, format!("unknown record `{n}`"))),
        MirType::Choice(n) if !module.choices.contains_key(n) => Err(verr(scope, format!("unknown choice `{n}`"))),
        MirType::Array(elem, _) => verify_type(module, elem, scope),
        _ => Ok(()),
    }
}

// @sace-calls verr
// @sace-calls verify_type
fn verify_decls(module: &MirModule) -> Result<(), MirError> {
    for (key, rec) in &module.records {
        if key != &rec.name || module.choices.contains_key(key) {
            return Err(verr("<module>", format!("invalid or duplicate record `{key}`")));
        }
        let mut fields = BTreeSet::new();
        for f in &rec.fields {
            if !fields.insert(f.name.as_str()) {
                return Err(verr(key, format!("duplicate field `{}` in `{key}`", f.name)));
            }
            verify_type(module, &f.ty, key)?;
        }
    }
    for (key, ch) in &module.choices {
        if key != &ch.name {
            return Err(verr("<module>", format!("choice key `{key}` mismatches `{}`", ch.name)));
        }
        let (mut names, mut tags) = (BTreeSet::new(), BTreeSet::new());
        for v in &ch.variants {
            if !names.insert(v.name.as_str()) || !tags.insert(v.tag) {
                return Err(verr(key, format!("duplicate variant `{}` or tag {} in `{key}`", v.name, v.tag)));
            }
            let mut fields = BTreeSet::new();
            for f in &v.fields {
                if !fields.insert(f.name.as_str()) {
                    return Err(verr(key, format!("duplicate field `{}` in `{}`", f.name, v.name)));
                }
                verify_type(module, &f.ty, key)?;
            }
        }
    }
    let (mut fns, mut exts) = (BTreeSet::new(), BTreeSet::new());
    for f in &module.functions {
        if !fns.insert(f.name.as_str()) {
            return Err(verr("<module>", format!("duplicate function `{}`", f.name)));
        }
    }
    for ext in &module.externs {
        if !exts.insert(ext.name.as_str()) || fns.contains(ext.name.as_str()) {
            return Err(verr("<module>", format!("duplicate callable `{}`", ext.name)));
        }
        let mut params = BTreeSet::new();
        for p in &ext.params {
            if !params.insert(p.name.as_str()) {
                return Err(verr(&ext.name, format!("duplicate parameter `{}`", p.name)));
            }
            verify_type(module, &p.ty, &ext.name)?;
        }
        verify_type(module, &ext.ret, &ext.name)?;
    }
    Ok(())
}

/// Structurally verify a `SAL-MIR` module for name uniqueness, type existence, local scoping,
/// expression/statement type consistency, call targets, and non-`Unit` control-flow termination.
///
/// # Errors
/// Returns [`MirError::Verify`] on the first structural or type invariant violation found.
// @sace-calls verify_decls
// @sace-calls verify_function
pub fn verify_mir(module: &MirModule) -> Result<(), MirError> {
    verify_decls(module)?;
    for func in &module.functions {
        verify_function(module, func)?;
    }
    Ok(())
}

struct FnCtx<'a> {
    module: &'a MirModule,
    func: &'a MirFunction,
    scopes: Vec<BTreeMap<String, MirType>>,
}

// @sace-calls verr
// @sace-calls verify_type
// @sace-calls verify_block
// @sace-calls block_returns_or_traps
fn verify_function(module: &MirModule, func: &MirFunction) -> Result<(), MirError> {
    verify_type(module, &func.ret, &func.name)?;
    let (mut root, mut modes) = (BTreeMap::new(), BTreeMap::new());
    for p in &func.params {
        verify_type(module, &p.ty, &func.name)?;
        if root.insert(p.name.clone(), p.ty.clone()).is_some() {
            return Err(verr(&func.name, format!("duplicate parameter `{}`", p.name)));
        }
        modes.insert(p.name.as_str(), p.mode);
    }
    for kept in &func.keep_decimals {
        if modes.get(kept.as_str()) != Some(&ParamMode::Edit) {
            return Err(verr(&func.name, format!("`keep_decimals` `{kept}` is not an `edit` param")));
        }
    }
    let mut ctx = FnCtx { module, func, scopes: vec![root] };
    verify_block(&mut ctx, &func.body)?;
    if func.ret != MirType::Unit && !block_returns_or_traps(&func.body, module) {
        return Err(verr(&func.name, format!("non-Unit function ({:?}) may fall through", func.ret)));
    }
    Ok(())
}

// @sace-calls verify_stmt
fn verify_block(ctx: &mut FnCtx<'_>, stmts: &[MirStmt]) -> Result<(), MirError> {
    ctx.scopes.push(BTreeMap::new());
    let mut res = Ok(());
    for stmt in stmts {
        if let Err(err) = verify_stmt(ctx, stmt) {
            res = Err(err);
            break;
        }
    }
    ctx.scopes.pop();
    res
}

// @sace-calls verr
// @sace-calls verify_type
// @sace-calls verify_expr
// @sace-calls verify_place
// @sace-calls verify_block
fn verify_stmt(ctx: &mut FnCtx<'_>, stmt: &MirStmt) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    match stmt {
        MirStmt::Let { name, ty, value } => {
            verify_type(ctx.module, ty, scope)?;
            verify_expr(ctx, value)?;
            if value.ty != *ty {
                return Err(verr(scope, format!("let `{name}` expects {ty:?}, got {:?}", value.ty)));
            }
            if let Some(s) = ctx.scopes.last_mut() { s.insert(name.clone(), ty.clone()); }
        }
        MirStmt::Assign { place, value } => {
            verify_place(ctx, place)?;
            verify_expr(ctx, value)?;
            if value.ty != place.ty {
                return Err(verr(scope, format!("assign `{}` expects {:?}, got {:?}", place.local, place.ty, value.ty)));
            }
        }
        MirStmt::If { cond, then_body, else_body } => {
            verify_expr(ctx, cond)?;
            if cond.ty != MirType::Bool { return Err(verr(scope, format!("`if` cond must be Bool, got {:?}", cond.ty))); }
            verify_block(ctx, then_body)?;
            verify_block(ctx, else_body)?;
        }
        MirStmt::While { cond, body } => {
            verify_expr(ctx, cond)?;
            if cond.ty != MirType::Bool { return Err(verr(scope, format!("`while` cond must be Bool, got {:?}", cond.ty))); }
            verify_block(ctx, body)?;
        }
        MirStmt::Match { scrutinee, arms } => {
            verify_expr(ctx, scrutinee)?;
            for arm in arms {
                let mut arm_scope = BTreeMap::new();
                match &arm.pattern {
                    MirPattern::Wildcard => {}
                    MirPattern::Bool(_) if scrutinee.ty == MirType::Bool => {}
                    MirPattern::Int(_) if matches!(scrutinee.ty, MirType::Int(_)) => {}
                    MirPattern::Bool(_) | MirPattern::Int(_) => return Err(verr(scope, format!("pattern mismatches {:?}", scrutinee.ty))),
                    MirPattern::Variant { name, tag, bindings } => {
                        let MirType::Choice(cn) = &scrutinee.ty else { return Err(verr(scope, format!("variant `{name}` on {:?}", scrutinee.ty))); };
                        let Some(v) = ctx.module.choices.get(cn).and_then(|c| c.variants.iter().find(|v| v.name == *name && v.tag == *tag)) else {
                            return Err(verr(scope, format!("unknown variant `{name}` (tag {tag}) on `{cn}`")));
                        };
                        for b in bindings {
                            verify_type(ctx.module, &b.ty, scope)?;
                            let Some(f) = v.fields.iter().find(|f| f.name == b.field) else {
                                return Err(verr(scope, format!("variant `{name}` has no field `{}`", b.field)));
                            };
                            if b.ty != f.ty || arm_scope.insert(b.local.clone(), b.ty.clone()).is_some() {
                                return Err(verr(scope, format!("invalid binding `{}` in `{name}`", b.local)));
                            }
                        }
                    }
                }
                ctx.scopes.push(arm_scope);
                let res = verify_block(ctx, &arm.body);
                ctx.scopes.pop();
                res?;
            }
        }
        MirStmt::TrapIf { cond, .. } => {
            verify_expr(ctx, cond)?;
            if cond.ty != MirType::Bool { return Err(verr(scope, format!("`trap_if` cond must be Bool, got {:?}", cond.ty))); }
        }
        MirStmt::Return(Some(val)) => {
            verify_expr(ctx, val)?;
            if val.ty != ctx.func.ret { return Err(verr(scope, format!("return expects {:?}, got {:?}", ctx.func.ret, val.ty))); }
        }
        MirStmt::Return(None) if ctx.func.ret != MirType::Unit => {
            return Err(verr(scope, format!("bare return in non-Unit function ({:?})", ctx.func.ret)));
        }
        MirStmt::Return(None) => {}
        MirStmt::Expr(e) => verify_expr(ctx, e)?,
    }
    Ok(())
}

// @sace-calls verr
// @sace-calls verify_type
fn verify_place(ctx: &FnCtx<'_>, place: &MirPlace) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    verify_type(ctx.module, &place.ty, scope)?;
    let Some(mut cur) = ctx.scopes.iter().rev().find_map(|s| s.get(&place.local)) else {
        return Err(verr(scope, format!("dangling local `{}` in place", place.local)));
    };
    for field in &place.fields {
        let Some(f) = ctx.module.record_field(cur, field) else {
            return Err(verr(scope, format!("place `{}` has no field `.{field}` on {cur:?}", place.local)));
        };
        cur = &f.ty;
    }
    if *cur != place.ty {
        return Err(verr(scope, format!("place `{}` resolved {cur:?}, annotated {:?}", place.local, place.ty)));
    }
    Ok(())
}

// @sace-calls verr
// @sace-calls verify_type
// @sace-calls verify_ops
// @sace-calls verify_call
// @sace-calls verify_fields
fn verify_expr(ctx: &FnCtx<'_>, expr: &MirExpr) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    verify_type(ctx.module, &expr.ty, scope)?;
    match &expr.kind {
        MirExprKind::Int(_) if matches!(expr.ty, MirType::Int(_)) => Ok(()),
        MirExprKind::Float(_) if matches!(expr.ty, MirType::Float32 | MirType::Float64) => Ok(()),
        MirExprKind::Bool(_) if expr.ty == MirType::Bool => Ok(()),
        MirExprKind::Str(_) if expr.ty == MirType::String => Ok(()),
        MirExprKind::DecLit(_) if expr.ty == MirType::Decimal => Ok(()),
        MirExprKind::Zero if !expr.ty.is_aggregate() => Ok(()),
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_)
        | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero => {
            Err(verr(scope, format!("literal mismatches annotated type {:?}", expr.ty)))
        }
        MirExprKind::Local(name) => match ctx.scopes.iter().rev().find_map(|s| s.get(name)) {
            Some(ty) if *ty == expr.ty => Ok(()),
            Some(ty) => Err(verr(scope, format!("local `{name}` has {ty:?}, used as {:?}", expr.ty))),
            None => Err(verr(scope, format!("dangling local `{name}`"))),
        },
        MirExprKind::Field { base, field } => {
            verify_expr(ctx, base)?;
            let Some(f) = ctx.module.record_field(&base.ty, field) else {
                return Err(verr(scope, format!("unknown field `.{field}` on {:?}", base.ty)));
            };
            if f.ty != expr.ty { return Err(verr(scope, format!("field `.{field}` has {:?}, expr has {:?}", f.ty, expr.ty))); }
            Ok(())
        }
        MirExprKind::Unary { .. } | MirExprKind::Binary { .. } | MirExprKind::Cast(_) => verify_ops(ctx, expr),
        MirExprKind::Call { callee, args } => verify_call(ctx, callee, args, &expr.ty),
        MirExprKind::Runtime { symbol, args, .. } => {
            let Some(spec) = BUILTIN_SPECS.iter().find(|s| s.rt_symbol == symbol) else {
                return Err(verr(scope, format!("unknown runtime builtin `{symbol}`")));
            };
            if args.len() != spec.arity() {
                return Err(verr(scope, format!("builtin `{symbol}` expects {} arg(s), got {}", spec.arity(), args.len())));
            }
            for a in args {
                verify_expr(ctx, a)?;
                if !matches!(a.ty.scalar_repr(), Some(ScalarRepr::I8 | ScalarRepr::I16 | ScalarRepr::I32 | ScalarRepr::I64)) {
                    return Err(verr(scope, format!("builtin `{symbol}` expects integer/handle arg, got {:?}", a.ty)));
                }
            }
            Ok(())
        }
        MirExprKind::Record { name, fields } => {
            let Some(rec) = ctx.module.records.get(name) else { return Err(verr(scope, format!("unknown record `{name}`"))); };
            if expr.ty != MirType::Record(name.clone()) { return Err(verr(scope, format!("record `{name}` annotated as {:?}", expr.ty))); }
            verify_fields(ctx, name, &rec.fields, fields)
        }
        MirExprKind::Variant { choice, tag, fields } => {
            let Some(ch) = ctx.module.choices.get(choice) else { return Err(verr(scope, format!("unknown choice `{choice}`"))); };
            if expr.ty != MirType::Choice(choice.clone()) { return Err(verr(scope, format!("variant of `{choice}` annotated as {:?}", expr.ty))); }
            let Some(v) = ch.variants.iter().find(|v| v.tag == *tag) else { return Err(verr(scope, format!("choice `{choice}` has no tag {tag}"))); };
            verify_fields(ctx, &v.name, &v.fields, fields)
        }
    }
}

// @sace-calls verr
fn verify_ops(ctx: &FnCtx<'_>, expr: &MirExpr) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    match &expr.kind {
        MirExprKind::Unary { op: UnaryOp::Not, operand } => {
            verify_expr(ctx, operand)?;
            if expr.ty != MirType::Bool || operand.ty.is_aggregate() || matches!(operand.ty, MirType::Float32 | MirType::Float64) {
                return Err(verr(scope, format!("invalid `not` on {:?} -> {:?}", operand.ty, expr.ty)));
            }
        }
        MirExprKind::Unary { op: UnaryOp::Neg, operand } => {
            verify_expr(ctx, operand)?;
            let signed = matches!(operand.ty, MirType::Decimal | MirType::Float32 | MirType::Float64)
                || matches!(operand.ty, MirType::Int(w) if w.is_signed());
            if !signed || expr.ty != operand.ty { return Err(verr(scope, format!("invalid negation on {:?} -> {:?}", operand.ty, expr.ty))); }
        }
        MirExprKind::Binary { op, lhs, rhs } => {
            verify_expr(ctx, lhs)?;
            verify_expr(ctx, rhs)?;
            if matches!(op, BinOp::And | BinOp::Or) {
                if expr.ty != MirType::Bool || lhs.ty.scalar_repr() != Some(ScalarRepr::I64) || rhs.ty.scalar_repr() != Some(ScalarRepr::I64) {
                    return Err(verr(scope, format!("logical `{op}` expects Bool/Int operands and Bool result")));
                }
                return Ok(());
            }
            if lhs.ty.is_aggregate() || !lhs.ty.same_layout(&rhs.ty) {
                return Err(verr(scope, format!("binary `{op}` mismatch: {:?} vs {:?}", lhs.ty, rhs.ty)));
            }
            let arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
            if (arith && !expr.ty.same_layout(&lhs.ty)) || (!arith && expr.ty != MirType::Bool) {
                return Err(verr(scope, format!("binary `{op}` result {:?} invalid for {:?}", expr.ty, lhs.ty)));
            }
        }
        MirExprKind::Cast(inner) => {
            verify_expr(ctx, inner)?;
            if inner.ty.is_aggregate() || expr.ty.is_aggregate() {
                return Err(verr(scope, format!("cast cannot involve aggregate {:?} -> {:?}", inner.ty, expr.ty)));
            }
        }
        _ => {}
    }
    Ok(())
}

// @sace-calls verr
// @sace-calls verify_place
fn verify_call(ctx: &FnCtx<'_>, callee: &str, args: &[MirArg], ret_ty: &MirType) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    let (params, expected_ret) = if let Some(f) = ctx.module.function(callee) {
        (&f.params, &f.ret)
    } else if let Some(ext) = ctx.module.extern_fn(callee) {
        (&ext.params, &ext.ret)
    } else {
        return Err(verr(scope, format!("call to unknown function or extern `{callee}`")));
    };
    if args.len() != params.len() {
        return Err(verr(scope, format!("call `{callee}` expects {} arg(s), got {}", params.len(), args.len())));
    }
    for (arg, p) in args.iter().zip(params) {
        match (p.mode, arg) {
            (ParamMode::Edit, MirArg::Place(place)) => {
                verify_place(ctx, place)?;
                if place.ty != p.ty { return Err(verr(scope, format!("call `{callee}` edit `{}` expects {:?}, got {:?}", p.name, p.ty, place.ty))); }
            }
            (ParamMode::Edit, MirArg::Value(_)) => return Err(verr(scope, format!("call `{callee}` edit `{}` requires place", p.name))),
            (_, MirArg::Place(_)) => return Err(verr(scope, format!("call `{callee}` param `{}` cannot take place", p.name))),
            (_, MirArg::Value(v)) => {
                verify_expr(ctx, v)?;
                if v.ty != p.ty { return Err(verr(scope, format!("call `{callee}` arg `{}` expects {:?}, got {:?}", p.name, p.ty, v.ty))); }
            }
        }
    }
    if ret_ty != expected_ret { return Err(verr(scope, format!("call `{callee}` returns {expected_ret:?}, annotated {ret_ty:?}"))); }
    Ok(())
}

// @sace-calls verr
fn verify_fields(ctx: &FnCtx<'_>, owner: &str, decl: &[MirField], fields: &[(String, MirExpr)]) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    let mut seen = BTreeSet::new();
    for (fname, val) in fields {
        verify_expr(ctx, val)?;
        if !seen.insert(fname.as_str()) { return Err(verr(scope, format!("duplicate field `{fname}` in `{owner}`"))); }
        let Some(f) = decl.iter().find(|f| f.name == *fname) else { return Err(verr(scope, format!("`{owner}` has no field `{fname}`"))); };
        if val.ty != f.ty { return Err(verr(scope, format!("field `{owner}.{fname}` expects {:?}, got {:?}", f.ty, val.ty))); }
    }
    if seen.len() != decl.len() { return Err(verr(scope, format!("`{owner}` expects {} field(s), got {}", decl.len(), seen.len()))); }
    Ok(())
}

fn block_returns_or_traps(stmts: &[MirStmt], module: &MirModule) -> bool {
    stmts.iter().any(|stmt| match stmt {
        MirStmt::Return(_) | MirStmt::TrapIf { cond: MirExpr { kind: MirExprKind::Bool(true), .. }, .. } => true,
        MirStmt::If { cond, then_body, else_body } => match cond.kind {
            MirExprKind::Bool(true) => block_returns_or_traps(then_body, module),
            MirExprKind::Bool(false) => block_returns_or_traps(else_body, module),
            _ => block_returns_or_traps(then_body, module) && block_returns_or_traps(else_body, module),
        },
        MirStmt::Match { scrutinee, arms } if !arms.is_empty() => {
            let exhaustive = arms.iter().any(|a| a.pattern == MirPattern::Wildcard)
                || match &scrutinee.ty {
                    MirType::Bool => arms.iter().any(|a| a.pattern == MirPattern::Bool(true)) && arms.iter().any(|a| a.pattern == MirPattern::Bool(false)),
                    MirType::Choice(name) => module.choices.get(name).is_some_and(|ch| {
                        let tags: BTreeSet<i64> = arms.iter().filter_map(|a| match a.pattern { MirPattern::Variant { tag, .. } => Some(tag), _ => None }).collect();
                        !ch.variants.is_empty() && ch.variants.iter().all(|v| tags.contains(&v.tag))
                    }),
                    _ => false,
                };
            exhaustive && arms.iter().all(|a| block_returns_or_traps(&a.body, module))
        }
        _ => false,
    })
}
