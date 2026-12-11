//! Statement-level `SAL-MIR` lowering: blocks with lexical scopes, assignments, structured
//! `If` / `While`, and `Match` arms with variant payload bindings.

use super::lower::FnLower;
use super::opt::block_terminates;
use super::{MirArm, MirBinding, MirChoice, MirError, MirExpr, MirPattern, MirStmt, MirType, ScalarRepr};
use sal_core::ast::{Expr, MatchArm, Pattern, Stmt};
use std::collections::BTreeMap;

impl FnLower<'_, '_> {
    pub(super) fn lower_block(&mut self, stmts: &[Stmt]) -> Result<Vec<MirStmt>, MirError> {
        self.scopes.push(BTreeMap::new());
        let mut out = Vec::new();
        let res = self.lower_stmts_into(stmts, &mut out);
        self.scopes.pop();
        res.map(|()| out)
    }

    // @sace-calls lower_stmt
    pub(super) fn lower_stmts_into(&mut self, stmts: &[Stmt], out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        for stmt in stmts {
            if block_terminates(out) {
                break;
            }
            self.lower_stmt(stmt, out)?;
        }
        Ok(())
    }

    // @sace-calls lower_cond
    // @sace-calls lower_match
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
                let name = self.bind(name, ty.clone());
                out.push(MirStmt::Let { name, ty, value: v });
            }
            Stmt::Assign { target, value, .. } => {
                let place = self.lower_place(target)?;
                let value = self.typed(value, &place.ty.clone(), "assignment")?;
                out.push(MirStmt::Assign { place, value });
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                let cond = self.lower_cond(cond)?;
                let then_body = self.lower_block(then_body)?;
                let else_body = self.lower_block(else_body)?;
                out.push(MirStmt::If { cond, then_body, else_body });
            }
            Stmt::While { cond, body, .. } => {
                let cond = self.lower_cond(cond)?;
                let body = self.lower_block(body)?;
                out.push(MirStmt::While { cond, body });
            }
            Stmt::Match { scrutinee, arms, .. } => self.lower_match(scrutinee, arms, out)?,
            Stmt::Return { value, .. } => self.lower_return(value.as_ref(), out)?,
            Stmt::Expr { expr, .. } => out.push(MirStmt::Expr(self.lower_expr(expr, None)?)),
        }
        Ok(())
    }

    fn lower_cond(&mut self, cond: &Expr) -> Result<MirExpr, MirError> {
        let c = self.lower_expr(cond, None)?;
        if c.ty.scalar_repr() != Some(ScalarRepr::I64) {
            return self.err(format!("condition must evaluate to Bool/Int, got {:?}", c.ty));
        }
        Ok(c)
    }

    // @sace-calls lower_arm
    fn lower_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        let scrutinee = self.lower_expr(scrutinee, None)?;
        let m = self.m;
        let choice = match &scrutinee.ty {
            MirType::Choice(c) => m.tys.choices.get(c),
            _ => None,
        };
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

    fn lower_arm(&mut self, arm: &MatchArm, choice: Option<&MirChoice>) -> Result<MirArm, MirError> {
        let pattern = match &arm.pattern {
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
        };
        Ok(MirArm { pattern, body: self.lower_block(&arm.body)? })
    }
}
