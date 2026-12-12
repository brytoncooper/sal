//! Control flow of the `FIR` lowering: `if` / `match` joins and continuations, `for` folds,
//! and the statement scans that decide between them.

use super::expr::{Builder, Env};
use super::lower::{FnCx, Tail, internal, unsupported};
use super::{FirArm, FirBind, FirError, FirExpr, FirPattern};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirPattern, MirStmt, MirType};
use std::collections::BTreeSet;

impl FnCx<'_> {
    // @sace-calls fresh
    /// `(pattern, body, MIR binding locals)` for each arm; a match that may not be exhaustive
    /// (no wildcard over an integer) gets an empty fall-through wildcard arm.
    #[allow(clippy::type_complexity)]
    pub(super) fn fir_arm_patterns<'m>(&mut self, scrut: &MirType, arms: &'m [crate::mir::MirArm]) -> Result<Vec<(FirPattern, &'m [MirStmt], Vec<(String, FirBind)>)>, FirError> {
        let mut out = Vec::new();
        for arm in arms {
            let (pattern, locals) = match &arm.pattern {
                MirPattern::Wildcard => (FirPattern::Wildcard, Vec::new()),
                MirPattern::Int(n) => (FirPattern::Int(*n), Vec::new()),
                MirPattern::Bool(v) => (FirPattern::Bool(*v), Vec::new()),
                MirPattern::Variant { name, tag, bindings } => {
                    let mut binds = Vec::new();
                    let mut locals = Vec::new();
                    for bnd in bindings {
                        let fb = self.fresh(self.ty(&bnd.ty)?, &bnd.local);
                        binds.push((bnd.field.clone(), fb.clone()));
                        locals.push((bnd.local.clone(), fb));
                    }
                    (FirPattern::Variant { name: name.clone(), tag: *tag, binds }, locals)
                }
            };
            out.push((pattern, arm.body.as_slice(), locals));
        }
        let exhaustive = matches!(scrut, MirType::Choice(_) | MirType::Bool) || out.iter().any(|(p, _, _)| *p == FirPattern::Wildcard);
        if !exhaustive {
            out.push((FirPattern::Wildcard, &[], Vec::new()));
        }
        Ok(out)
    }

    // @sace-calls fir_rebind
    // @sace-calls internal
    // @sace-calls fir_seq
    // @sace-calls fresh
    /// An `if` (`cond`) or `match` (`scrutinee`) statement. Without an exit inside, assigned
    /// outer locals join through one multi-binding `Let`; with one, each arm continues with the
    /// rest of the function (continuation passing).
    #[allow(clippy::type_complexity)]
    pub(super) fn fir_branches(
        &mut self,
        cond: Option<FirExpr>,
        scrutinee: Option<FirExpr>,
        arms: Vec<(FirPattern, &[MirStmt], Vec<(String, FirBind)>)>,
        rest: &[&[MirStmt]],
        env: Env,
        tail: &Tail<'_>,
    ) -> Result<FirExpr, FirError> {
        let exits = arms.iter().any(|(_, body, _)| fir_has_exit(body));
        let joined: Vec<String> = if exits { Vec::new() } else { fir_assigned_outer(arms.iter().map(|(_, b, _)| *b)) };
        let mut lowered = Vec::new();
        for (pattern, body, locals) in arms {
            let mut arm_env = env.clone();
            for (local, fb) in &locals {
                arm_env.insert(local.clone(), (fb.var, fb.ty.clone()));
            }
            let e = if exits {
                let mut seq: Vec<&[MirStmt]> = vec![body];
                seq.extend_from_slice(rest);
                self.fir_seq(&seq, arm_env, tail)?
            } else {
                self.fir_seq(&[body], arm_env, &Tail::Join(&joined))?
            };
            lowered.push(FirArm { pattern, body: e });
        }
        let value = match (cond, scrutinee) {
            (Some(c), _) => {
                let mut it = lowered.into_iter().map(|a| a.body);
                let (t, e) = (it.next(), it.next());
                let (Some(t), Some(e)) = (t, e) else { return Err(internal(&self.fn_name, "`if` without two arms")) };
                FirExpr::Ite { cond: Box::new(c), then_e: Box::new(t), else_e: Box::new(e) }
            }
            (None, Some(s)) => FirExpr::Match { scrutinee: Box::new(s), arms: lowered },
            (None, None) => return Err(internal(&self.fn_name, "branch without condition")),
        };
        if exits {
            return Ok(value);
        }
        let (binds, env) = self.fir_rebind(&joined, env)?;
        let body = self.fir_seq(rest, env, tail)?;
        Ok(FirExpr::Let { binds, value: Box::new(value), body: Box::new(body) })
    }

    // @sace-calls unsupported
    // @sace-calls fresh
    /// Fresh binders for `names` (typed from `env`, or from their first assignment), and `env`
    /// with `names` rebound to them.
    pub(super) fn fir_rebind(&mut self, names: &[String], mut env: Env) -> Result<(Vec<FirBind>, Env), FirError> {
        let mut binds = Vec::new();
        for n in names {
            let ty = match env.get(n) {
                Some((_, ty)) => ty.clone(),
                None => return Err(unsupported(&self.fn_name, format!("a join of local `{n}` that is not defined before the branch"))),
            };
            let fb = self.fresh(ty, n);
            env.insert(n.clone(), (fb.var, fb.ty.clone()));
            binds.push(fb);
        }
        Ok((binds, env))
    }

    // @sace-calls unsupported
    // @sace-calls fir_lower_expr
    // @sace-calls fir_rebind
    // @sace-calls fir_seq
    // @sace-calls fresh
    // @sace-calls atom
    #[allow(clippy::too_many_arguments)]
    pub(super) fn fir_for(
        &mut self,
        (var, ty): (&String, &MirType),
        start: &MirExpr,
        end: &MirExpr,
        body: &[MirStmt],
        b: &mut Builder,
        rest: &[&[MirStmt]],
        mut env: Env,
        tail: &Tail<'_>,
    ) -> Result<FirExpr, FirError> {
        if fir_has_exit(body) {
            return Err(unsupported(&self.fn_name, "`return`, `break` or `continue` inside a `for` loop"));
        }
        let var_ty = self.ty(ty)?;
        let s = self.fir_lower_expr(start, b, &mut env)?;
        let s = b.atom(self, s, var_ty.clone(), "$start");
        let e = self.fir_lower_expr(end, b, &mut env)?;
        let e = b.atom(self, e, var_ty.clone(), "$end");
        let state_names = fir_assigned_outer(std::iter::once(body));
        let mut init = Vec::new();
        for n in &state_names {
            let (v, _) = env.get(n).ok_or_else(|| unsupported(&self.fn_name, format!("loop state `{n}` not defined before the loop")))?;
            init.push(FirExpr::Var(*v));
        }
        let (state, mut body_env) = self.fir_rebind(&state_names, env.clone())?;
        let iv = self.fresh(var_ty, var);
        body_env.insert(var.clone(), (iv.var, iv.ty.clone()));
        let body_e = self.fir_seq(&[body], body_env, &Tail::Join(&state_names))?;
        let fold = FirExpr::ForRange { var: iv, start: Box::new(s), end: Box::new(e), state, init, body: Box::new(body_e) };
        let (outs, env) = self.fir_rebind(&state_names, env)?;
        let after = self.fir_seq(rest, env, tail)?;
        Ok(FirExpr::Let { binds: outs, value: Box::new(fold), body: Box::new(after) })
    }
}

/// `true` if `stmts` contain a `return`, `break` or `continue` at any depth.
pub(super) fn fir_has_exit(stmts: &[MirStmt]) -> bool {
    stmts.iter().any(|s| match s {
        MirStmt::Return(_) | MirStmt::Break | MirStmt::Continue => true,
        MirStmt::If { then_body, else_body, .. } => fir_has_exit(then_body) || fir_has_exit(else_body),
        MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => fir_has_exit(body),
        MirStmt::Match { arms, .. } => arms.iter().any(|a| fir_has_exit(&a.body)),
        _ => false,
    })
}

// @sace-calls site_expr_children
/// Locals assigned in `blocks` (assignment, `arraySet`, or `edit` argument) that are not
/// declared inside them, in first-occurrence order.
pub(super) fn fir_assigned_outer<'b>(blocks: impl Iterator<Item = &'b [MirStmt]>) -> Vec<String> {
    let mut declared = BTreeSet::new();
    let mut assigned: Vec<String> = Vec::new();
    let mut stack: Vec<&MirStmt> = Vec::new();
    for block in blocks {
        stack.extend(block.iter().rev());
        while let Some(s) = stack.pop() {
            let mut exprs: Vec<&MirExpr> = Vec::new();
            match s {
                MirStmt::Let { name, value, .. } => {
                    declared.insert(name.clone());
                    exprs.push(value);
                }
                MirStmt::Assign { place, value } => {
                    assigned.push(place.local.clone());
                    exprs.push(value);
                }
                MirStmt::ArraySet { place, index, value } => {
                    assigned.push(place.local.clone());
                    exprs.extend([index, value]);
                }
                MirStmt::If { cond, then_body, else_body } => {
                    exprs.push(cond);
                    stack.extend(else_body.iter().rev());
                    stack.extend(then_body.iter().rev());
                }
                MirStmt::While { cond, body } => {
                    exprs.push(cond);
                    stack.extend(body.iter().rev());
                }
                MirStmt::ForRange { var, start, end, body, .. } => {
                    declared.insert(var.clone());
                    exprs.extend([start, end]);
                    stack.extend(body.iter().rev());
                }
                MirStmt::Match { scrutinee, arms } => {
                    exprs.push(scrutinee);
                    for arm in arms.iter().rev() {
                        if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                            declared.extend(bindings.iter().map(|b| b.local.clone()));
                        }
                        stack.extend(arm.body.iter().rev());
                    }
                }
                MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => exprs.push(e),
                MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => {}
            }
            while let Some(e) = exprs.pop() {
                if let MirExprKind::Call { args, .. } = &e.kind {
                    assigned.extend(args.iter().filter_map(|a| if let MirArg::Place(p) = a { Some(p.local.clone()) } else { None }));
                }
                exprs.extend(crate::mir::sites::site_expr_children(e));
            }
        }
    }
    let mut seen = BTreeSet::new();
    assigned.into_iter().filter(|n| !declared.contains(n) && seen.insert(n.clone())).collect()
}
