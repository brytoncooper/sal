//! Statement lowering for [`super::p111_branch`]: branch bodies, blocks, `for` ranges
//! (index hoisted, increment before the body) and loops whose condition holds a branch.

#![forbid(unsafe_code)]

use super::p111_branch::{Lowerer, Sink, assign, bool_ty, let_stmt};
use super::p111_walk::{binds_name, contains_branch, is_loose, mentions, rename_vars};
use sal_core::ast::{BinOp, Expr, MatchArm, Stmt, TypeExpr, UnaryOp};

impl Lowerer<'_> {
    /// Emits a branch expression as a statement whose value tails flow into `sink`.
    // @sace-calls expr
    // @sace-calls branch_body
    // @sace-calls arm
    // @sace-calls ty_of
    // @sace-calls assign
    // @sace-calls bool_ty
    pub(super) fn branch_stmt(&mut self, expr: &Expr, sink: Sink<'_>, out: &mut Vec<Stmt>) {
        match expr {
            Expr::If { cond, then_body, else_body, span } => {
                let cond = self.expr(cond, Some(&bool_ty()), out);
                if self.diverged {
                    return;
                }
                let then_body = self.branch_body(then_body, sink);
                let else_body = self.branch_body(else_body, sink);
                out.push(Stmt::If { cond, then_body, else_body, span: *span });
            }
            Expr::Match { scrutinee, arms, span } => {
                let scrutinee = self.expr(scrutinee, None, out);
                if self.diverged {
                    return;
                }
                let scr_ty = self.ty_of(&scrutinee);
                let arms = arms.iter().map(|arm| self.arm(arm, scr_ty.as_ref(), sink)).collect();
                out.push(Stmt::Match { scrutinee, arms, span: *span });
            }
            other => match sink {
                Some((tmp, ty)) => {
                    let value = self.expr(other, Some(ty), out);
                    if !self.diverged {
                        out.push(assign(tmp, value, other.span()));
                    }
                }
                None => {
                    let value = self.expr(other, None, out);
                    if !self.diverged {
                        out.push(Stmt::Expr { expr: value, span: other.span() });
                    }
                }
            },
        }
    }

    // @sace-calls stmt
    // @sace-calls branch_stmt
    fn branch_body(&mut self, body: &[Stmt], sink: Sink<'_>) -> Vec<Stmt> {
        let saved = self.locals.clone();
        let mut out = Vec::new();
        if let Some((tail, init)) = body.split_last() {
            for stmt in init {
                self.stmt(stmt, &mut out);
                if self.diverged {
                    break;
                }
            }
            match tail {
                _ if self.diverged => {}
                Stmt::Expr { expr, .. } => self.branch_stmt(expr, sink, &mut out),
                other => self.stmt(other, &mut out),
            }
        }
        self.locals = saved;
        self.diverged = false;
        out
    }

    // @sace-calls arm_bindings
    // @sace-calls branch_body
    // @sace-calls block
    fn arm(&mut self, arm: &MatchArm, scr_ty: Option<&TypeExpr>, sink: Sink<'_>) -> MatchArm {
        let saved = self.locals.clone();
        let binds = self.arm_bindings(scr_ty, arm);
        self.locals.extend(binds);
        let body = match sink {
            Some(_) => self.branch_body(&arm.body, sink),
            None => self.block(&arm.body),
        };
        self.locals = saved;
        MatchArm { pattern: arm.pattern.clone(), body, span: arm.span }
    }

    // @sace-calls stmt
    pub(super) fn block(&mut self, stmts: &[Stmt]) -> Vec<Stmt> {
        let saved = self.locals.clone();
        let mut out = Vec::new();
        for stmt in stmts {
            self.stmt(stmt, &mut out);
            if self.diverged {
                break;
            }
        }
        self.locals = saved;
        self.diverged = false;
        out
    }

    // @sace-calls ty_of
    // @sace-calls expr
    // @sace-calls fresh
    // @sace-calls loop_var
    // @sace-calls mentions
    // @sace-calls block
    // @sace-calls let_stmt
    // @sace-calls assign
    fn for_range(&mut self, stmt: &Stmt, out: &mut Vec<Stmt>) {
        let Stmt::ForRange { var, start, end, body, span } = stmt else { return };
        let span = *span;
        let ty = if !is_loose(start) {
            self.ty_of(start)
        } else if !is_loose(end) {
            self.ty_of(end)
        } else {
            Some(TypeExpr::named("Int"))
        };
        let Some(ty) = ty.filter(|t| self.ctx.int_width(t).is_some()) else {
            out.push(stmt.clone());
            return;
        };
        let low = self.expr(start, Some(&ty), out);
        if self.diverged {
            return;
        }
        let index = self.fresh("sal_ix");
        out.push(let_stmt(true, &index, &ty, low, span));
        self.locals.insert(index.clone(), ty.clone());
        let high = self.expr(end, Some(&ty), out);
        if self.diverged {
            return;
        }
        let limit = self.fresh("sal_hi");
        out.push(let_stmt(false, &limit, &ty, high, span));
        self.locals.insert(limit.clone(), ty.clone());
        let (name, body) = self.loop_var(var, body);
        let current = Expr::Var(index.clone(), span);
        let mut lowered = Vec::new();
        if name != "_" && mentions(&body, &name) {
            lowered.push(let_stmt(false, &name, &ty, current.clone(), span));
        }
        let step = Expr::Binary { op: BinOp::Add, lhs: Box::new(current.clone()), rhs: Box::new(Expr::IntLit(1, span)), span };
        lowered.push(assign(&index, step, span));
        let saved = self.locals.clone();
        self.locals.insert(name, ty);
        lowered.extend(self.block(&body));
        self.locals = saved;
        let cond = Expr::Binary { op: BinOp::Lt, lhs: Box::new(current), rhs: Box::new(Expr::Var(limit, span)), span };
        out.push(Stmt::While { cond, body: lowered, span });
    }

    /// Gives a loop variable bound more than once in the function a unique name, so
    /// flat-scoped targets (IEC 61131-3 `VAR` blocks) never see a redeclaration.
    // @sace-calls binds_name
    // @sace-calls rename_vars
    // @sace-calls fresh
    fn loop_var(&mut self, var: &str, body: &[Stmt]) -> (String, Vec<Stmt>) {
        if var == "_" || self.bindings.get(var).copied().unwrap_or(0) <= 1 || binds_name(body, var) {
            return (var.to_string(), body.to_vec());
        }
        let fresh = self.fresh(&format!("{}_r", var.trim_end_matches('_')));
        let mut body = body.to_vec();
        rename_vars(&mut body, var, &fresh);
        (fresh, body)
    }

    // @sace-calls expr
    // @sace-calls ty_of
    // @sace-calls block
    // @sace-calls for_range
    // @sace-calls branch_stmt
    // @sace-calls arm
    // @sace-calls contains_branch
    // @sace-calls bool_ty
    fn stmt(&mut self, stmt: &Stmt, out: &mut Vec<Stmt>) {
        match stmt {
            Stmt::Let { mutable, name, ty, value, span } => {
                let want = ty.clone().or_else(|| self.ty_of(value));
                let value = self.expr(value, want.as_ref(), out);
                if self.diverged {
                    return;
                }
                out.push(Stmt::Let { mutable: *mutable, name: name.clone(), ty: ty.clone(), value, span: *span });
                if let Some(t) = want {
                    self.locals.insert(name.clone(), t);
                }
            }
            Stmt::Assign { target, value, span } => {
                let want = self.ty_of(target);
                let value = self.expr(value, want.as_ref(), out);
                if self.diverged {
                    return;
                }
                out.push(Stmt::Assign { target: target.clone(), value, span: *span });
            }
            Stmt::If { cond, then_body, else_body, span } => {
                let cond = self.expr(cond, Some(&bool_ty()), out);
                if self.diverged {
                    return;
                }
                let (then_body, else_body) = (self.block(then_body), self.block(else_body));
                out.push(Stmt::If { cond, then_body, else_body, span: *span });
            }
            Stmt::While { cond, body, span } if contains_branch(cond) => {
                let mut lowered = Vec::new();
                let cond = self.expr(cond, Some(&bool_ty()), &mut lowered);
                if self.diverged {
                    // The first condition evaluation already leaves: no loop is entered.
                    out.extend(lowered);
                    return;
                }
                let exit = Expr::Unary { op: UnaryOp::Not, expr: Box::new(cond), span: *span };
                lowered.push(Stmt::If { cond: exit, then_body: vec![Stmt::Break(*span)], else_body: Vec::new(), span: *span });
                lowered.extend(self.block(body));
                out.push(Stmt::While { cond: Expr::BoolLit(true, *span), body: lowered, span: *span });
            }
            Stmt::While { cond, body, span } => {
                let body = self.block(body);
                out.push(Stmt::While { cond: cond.clone(), body, span: *span });
            }
            Stmt::ForRange { .. } => self.for_range(stmt, out),
            Stmt::Match { scrutinee, arms, span } => {
                let scrutinee = self.expr(scrutinee, None, out);
                if self.diverged {
                    return;
                }
                let scr_ty = self.ty_of(&scrutinee);
                let arms = arms.iter().map(|arm| self.arm(arm, scr_ty.as_ref(), None)).collect();
                out.push(Stmt::Match { scrutinee, arms, span: *span });
            }
            Stmt::Return { value: Some(value), span } => {
                let ret = self.ret.clone();
                let value = self.expr(value, Some(&ret), out);
                if self.diverged {
                    return;
                }
                out.push(Stmt::Return { value: Some(value), span: *span });
            }
            Stmt::Expr { expr: expr @ (Expr::If { .. } | Expr::Match { .. }), .. } => self.branch_stmt(expr, None, out),
            Stmt::Expr { expr, span } => {
                let expr = self.expr(expr, None, out);
                if !self.diverged {
                    out.push(Stmt::Expr { expr, span: *span });
                }
            }
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => out.push(stmt.clone()),
        }
    }
}
