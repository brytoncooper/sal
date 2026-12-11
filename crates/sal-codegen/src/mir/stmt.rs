//! Statement-level `SAL-MIR` lowering: blocks with lexical scopes, assignments, structured
//! `If` / `While` / `ForRange` with `Break` / `Continue`, and `Match` arms with variant payload
//! bindings. Expression preambles (`if` / `match` expressions, lazy `&&` / `||`, `assert*`,
//! `arraySet`) are flushed in evaluation order right before the statement that uses them.

use super::lower::{FnLower, not};
use super::opt::block_terminates;
use super::{MirArm, MirBinding, MirChoice, MirError, MirExpr, MirExprKind, MirModule, MirPattern, MirStmt, MirType, ScalarRepr};
use sal_core::ast::{Expr, MatchArm, Pattern, Stmt};
use std::collections::BTreeMap;

// @sace-calls block_terminates
/// `true` if control never falls off the end of freshly lowered `stmts`. Checked matches are
/// always exhaustive, so a match whose arms all end is itself an end (unlike hand-built MIR).
pub(super) fn lowered_ends(stmts: &[MirStmt]) -> bool {
    match stmts.last() {
        Some(MirStmt::Match { arms, .. }) => !arms.is_empty() && arms.iter().all(|a| lowered_ends(&a.body)),
        Some(MirStmt::If { then_body, else_body, .. }) => lowered_ends(then_body) && lowered_ends(else_body),
        _ => block_terminates(stmts),
    }
}

/// Choice layout of a scrutinee type (`None` for scalars).
pub(super) fn choice_of<'x>(tys: &'x MirModule, ty: &MirType) -> Option<&'x MirChoice> {
    match ty {
        MirType::Choice(c) => tys.choices.get(c),
        _ => None,
    }
}

impl FnLower<'_, '_> {
    pub(super) fn lower_block(&mut self, stmts: &[Stmt]) -> Result<Vec<MirStmt>, MirError> {
        self.scopes.push(BTreeMap::new());
        let mut out = Vec::new();
        let res = self.lower_stmts_into(stmts, &mut out);
        self.scopes.pop();
        res.map(|()| out)
    }

    /// Move pending expression preamble statements into `out`.
    pub(super) fn flush(&mut self, out: &mut Vec<MirStmt>) {
        out.append(&mut self.pre);
    }

    // @sace-calls lowered_ends
    // @sace-calls lower_stmt
    pub(super) fn lower_stmts_into(&mut self, stmts: &[Stmt], out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        for stmt in stmts {
            if lowered_ends(out) {
                break;
            }
            self.lower_stmt(stmt, out)?;
        }
        Ok(())
    }

    // @sace-calls lowered_ends
    // @sace-calls flush
    // @sace-calls lower_cond
    // @sace-calls lower_match
    // @sace-calls lower_loop
    fn lower_stmt(&mut self, stmt: &Stmt, out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                let hint = ty.as_ref().map(|t| self.m.resolve(t));
                let v = self.lower_expr(value, hint.as_ref())?;
                let ty = match hint {
                    Some(h) if !v.ty.is_aggregate() => {
                        if !h.same_layout(&v.ty) {
                            return self.err(format!("let `{name}` type mismatch: expected {h:?}, got {:?}", v.ty));
                        }
                        h
                    }
                    _ => v.ty.clone(),
                };
                self.flush(out);
                if !lowered_ends(out) {
                    let name = self.bind(name, ty.clone());
                    out.push(MirStmt::Let { name, ty, value: v });
                }
            }
            Stmt::Assign { target, value, .. } => {
                let place = self.lower_place(target)?;
                let value = self.typed(value, &place.ty.clone(), "assignment")?;
                self.flush(out);
                if !lowered_ends(out) {
                    out.push(MirStmt::Assign { place, value });
                }
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                let cond = self.lower_cond(cond)?;
                self.flush(out);
                if lowered_ends(out) {
                    return Ok(());
                }
                let then_body = self.lower_block(then_body)?;
                let else_body = self.lower_block(else_body)?;
                out.push(MirStmt::If { cond, then_body, else_body });
            }
            Stmt::While { .. } | Stmt::ForRange { .. } => self.lower_loop(stmt, out)?,
            Stmt::Break(_) => out.push(MirStmt::Break),
            Stmt::Continue(_) => out.push(MirStmt::Continue),
            Stmt::Match { scrutinee, arms, .. } => self.lower_match(scrutinee, arms, out)?,
            Stmt::Return { value, .. } => self.lower_return(value.as_ref(), out)?,
            Stmt::Expr { expr, .. } => {
                let e = self.lower_expr(expr, None)?;
                self.flush(out);
                if !lowered_ends(out) && !matches!(e.kind, MirExprKind::Zero) {
                    out.push(MirStmt::Expr(e));
                }
            }
        }
        Ok(())
    }

    // @sace-calls lower_cond
    // @sace-calls spill_at
    // @sace-calls flush
    // @sace-calls not
    // @sace-calls lower_block
    // @sace-calls lower_stmts_into
    /// `While` (a condition preamble is re-run every iteration inside the body) and `ForRange`
    /// (bounds typed like the checker: an untyped literal bound takes its sibling's type). A
    /// condition or bound that always diverges runs once and the dead loop is dropped.
    fn lower_loop(&mut self, stmt: &Stmt, out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        if let Stmt::While { cond, body, .. } = stmt {
            let cond = self.lower_cond(cond)?;
            if lowered_ends(&self.pre) {
                self.flush(out);
                return Ok(());
            }
            let cond_pre = std::mem::take(&mut self.pre);
            let body = self.lower_block(body)?;
            if cond_pre.is_empty() {
                out.push(MirStmt::While { cond, body });
            } else {
                let mut full = cond_pre;
                full.push(MirStmt::If { cond: not(cond), then_body: vec![MirStmt::Break], else_body: Vec::new() });
                full.extend(body);
                out.push(MirStmt::While { cond: MirExpr::new(MirType::Bool, MirExprKind::Bool(true)), body: full });
            }
            return Ok(());
        }
        let Stmt::ForRange { var, start, end, body, .. } = stmt else {
            return self.err("expected a loop statement");
        };
        let swap = start.is_untyped_numeric() && !end.is_untyped_numeric();
        let (first, second) = if swap { (end, start) } else { (start, end) };
        let x = self.lower_expr(first, None)?;
        if lowered_ends(&self.pre) {
            self.flush(out);
            return Ok(());
        }
        let mark = self.pre.len();
        let y = self.lower_expr(second, Some(&x.ty))?;
        if lowered_ends(&self.pre) {
            self.flush(out);
            return Ok(());
        }
        let x = self.spill_at(mark, x);
        let (start, end) = if swap { (y, x) } else { (x, y) };
        let ty = start.ty.clone();
        if !matches!(ty, MirType::Int(_)) || end.ty != ty {
            return self.err(format!("`for` range bounds must share one integer type, got {ty:?} and {:?}", end.ty));
        }
        self.flush(out);
        self.scopes.push(BTreeMap::new());
        let var = self.bind(var, ty.clone());
        let mut lowered = Vec::new();
        let res = self.lower_stmts_into(body, &mut lowered);
        self.scopes.pop();
        res?;
        out.push(MirStmt::ForRange { var, ty, start, end, body: lowered });
        Ok(())
    }

    // @sace-calls lowered_ends
    /// A `Bool` / `Int` condition (lowered against a `Bool` hint so an all-diverging `if` /
    /// `match` condition is a dead `Bool`; callers stop once its preamble has ended).
    pub(super) fn lower_cond(&mut self, cond: &Expr) -> Result<MirExpr, MirError> {
        let c = self.lower_expr(cond, Some(&MirType::Bool))?;
        if lowered_ends(&self.pre) {
            return Ok(MirExpr::new(MirType::Bool, MirExprKind::Zero));
        }
        if c.ty.scalar_repr() != Some(ScalarRepr::I64) {
            return self.err(format!("condition must evaluate to Bool/Int, got {:?}", c.ty));
        }
        Ok(c)
    }

    // @sace-calls choice_of
    // @sace-calls flush
    // @sace-calls lower_arm
    fn lower_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        let scrutinee = self.lower_expr(scrutinee, None)?;
        self.flush(out);
        if lowered_ends(out) {
            return Ok(());
        }
        let m = self.m;
        let choice = choice_of(&m.tys, &scrutinee.ty);
        let mut mir_arms = Vec::with_capacity(arms.len());
        for arm in arms {
            self.scopes.push(BTreeMap::new());
            let res = self.lower_arm(arm, choice);
            self.scopes.pop();
            let arm = res?;
            let wildcard = arm.pattern == MirPattern::Wildcard;
            mir_arms.push(arm);
            if wildcard {
                break;
            }
        }
        out.push(MirStmt::Match { scrutinee, arms: mir_arms });
        Ok(())
    }

    // @sace-calls lower_pattern
    fn lower_arm(&mut self, arm: &MatchArm, choice: Option<&MirChoice>) -> Result<MirArm, MirError> {
        let pattern = self.lower_pattern(&arm.pattern, choice)?;
        Ok(MirArm { pattern, body: self.lower_block(&arm.body)? })
    }

    /// Lower a pattern, binding variant payload locals in the current (arm) scope.
    pub(super) fn lower_pattern(&mut self, pattern: &Pattern, choice: Option<&MirChoice>) -> Result<MirPattern, MirError> {
        Ok(match pattern {
            Pattern::Wildcard => MirPattern::Wildcard,
            Pattern::Int(n) => MirPattern::Int(*n),
            Pattern::Bool(b) => MirPattern::Bool(*b),
            Pattern::Variant { name, bindings } => {
                let Some(c) = choice else {
                    return self.err(format!("variant pattern `{name}` on non-choice scrutinee"));
                };
                let Some(v) = c.variants.iter().find(|v| v.name == *name) else {
                    return self.err(format!("unknown variant `{name}` for `{}`", c.name));
                };
                if bindings.len() != v.fields.len() {
                    return self.err(format!("pattern `{name}` binds {} field(s), expected {}", bindings.len(), v.fields.len()));
                }
                let mut out = Vec::with_capacity(bindings.len());
                for (b, f) in bindings.iter().zip(&v.fields).filter(|(b, _)| b.as_str() != "_") {
                    let local = self.bind(b, f.ty.clone());
                    out.push(MirBinding { local, field: f.name.clone(), ty: f.ty.clone() });
                }
                MirPattern::Variant { name: name.clone(), tag: v.tag, bindings: out }
            }
        })
    }
}
