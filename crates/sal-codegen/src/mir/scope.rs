//! Lexical scopes and MVS ownership of `Own` boxes during `SAL-MIR` lowering.
//!
//! A value *needs drop* when it holds `Own` handles inline ([`MirModule::needs_drop`]). Every
//! owned local (`let` / `var`, `take` parameters, owned compiler temporaries) is registered
//! with its scope depth and released by an explicit [`MirStmt::Drop`] (free, then zero) when
//! the scope falls through, on `break` / `continue` out of it, and on `return`. Overwriting a
//! place drops the old value after the new one is computed.
//!
//! Expressions are *borrowed* (places, match bindings, peeking `unbox`) or *fresh* (calls,
//! constructors, `own`, clones). A borrowed value entering an owning position (`let`,
//! assignment, `return`, constructor field, `take` argument, `own`) is deep-cloned, except a
//! `take x` / the overwritten local of `x = ...x...` / `return x`, which *move* (copy the
//! handles, then zero the source so its later drop is a no-op). A fresh value in a read
//! position is parked in an owned temporary so it is dropped with its scope.
//!
//! Owned temporaries are declared (zeroed) before the statement whose preamble fills them, so
//! their drop is in scope and harmless on paths that never assigned them.
//!
//! [`MirModule::needs_drop`]: super::MirModule::needs_drop

use super::lower::{FnLower, not};
use super::stmt::lowered_ends;
use super::{MirError, MirExpr, MirExprKind, MirPlace, MirStmt, MirType, TRAP_CONTRACT, ViewOp};
use sal_core::ast::{CallArg, ContractClause, Expr, ParamMode};

fn whole(local: &str, ty: &MirType) -> MirPlace {
    MirPlace { local: local.to_string(), fields: Vec::new(), ty: ty.clone() }
}

fn read_local(local: &str, ty: &MirType) -> MirExpr {
    MirExpr::new(ty.clone(), MirExprKind::Local(local.to_string()))
}

/// `true` if `e` reads storage owned elsewhere (a place, a binding, a peeking `unbox`, a
/// slice element), so owning its value requires a deep copy or a move.
pub(super) fn is_borrowed(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::ArrayGet { .. } => true,
        MirExprKind::Unbox { take, .. } => !take,
        MirExprKind::View { op, .. } => *op == ViewOp::SliceGet,
        _ => false,
    }
}

/// Occurrences of variable `name` in `e` (`2`, i.e. "not exactly once", for branch
/// expressions whose statements are not scanned).
pub(super) fn var_uses(e: &Expr, name: &str) -> usize {
    match e {
        Expr::Var(n, _) => usize::from(n == name),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => 0,
        Expr::UnitWrap { expr, .. } | Expr::Cast { expr, .. } | Expr::Unary { expr, .. } | Expr::Old { expr, .. } => var_uses(expr, name),
        Expr::FieldAccess { base, .. } => var_uses(base, name),
        Expr::Binary { lhs, rhs, .. } => var_uses(lhs, name) + var_uses(rhs, name),
        Expr::ArrayLit { elements, .. } => elements.iter().map(|x| var_uses(x, name)).sum(),
        Expr::Call { args, .. } => args.iter().map(|a| var_uses(&a.expr, name)).sum(),
        Expr::MethodCall { .. } | Expr::Try { .. } | Expr::If { .. } | Expr::Match { .. } => 2,
    }
}

impl FnLower<'_, '_> {
    /// `true` if values of `ty` hold `Own` boxes (and so are dropped, cloned or moved).
    pub(super) fn owning(&self, ty: &MirType) -> bool {
        self.m.tys.needs_drop(ty)
    }

    /// Register `local` as owned by the innermost scope (a no-op for non-owning types).
    pub(super) fn own_local(&mut self, local: &str, ty: &MirType) {
        if self.owning(ty) {
            self.owned.push((self.scopes.len(), local.to_string(), ty.clone()));
        }
    }

    fn is_owned(&self, local: &str) -> bool {
        self.owned.iter().any(|(_, l, _)| l == local)
    }

    /// `Drop`s, innermost first, of every owned local deeper than scope depth `base`.
    pub(super) fn drops_above(&self, base: usize) -> Vec<MirStmt> {
        let deeper = self.owned.iter().rev().filter(|(depth, ..)| *depth > base);
        deeper.map(|(_, local, ty)| MirStmt::Drop(whole(local, ty))).collect()
    }

    /// Forget the innermost scope and its owned locals without dropping them.
    pub(super) fn discard_scope(&mut self) {
        let depth = self.scopes.len();
        self.owned.retain(|(d, ..)| *d < depth);
        self.scopes.pop();
    }

    // @sace-calls drops_above
    // @sace-calls discard_scope
    // @sace-calls lowered_ends
    /// Close the innermost scope, dropping its owned locals at the end of `out` unless control
    /// already left it.
    pub(super) fn close_scope(&mut self, out: &mut Vec<MirStmt>) {
        if !lowered_ends(out) {
            out.extend(self.drops_above(self.scopes.len().saturating_sub(1)));
        }
        self.discard_scope();
    }

    // @sace-calls own_local
    /// Declare the owned temporary `name` (zeroed) ahead of the current statement.
    pub(super) fn hoist_owned(&mut self, name: &str, ty: &MirType) {
        let zero = MirExpr::new(ty.clone(), MirExprKind::Zero);
        self.hoisted.push(MirStmt::Let { name: name.to_string(), ty: ty.clone(), value: zero });
        self.own_local(name, ty);
    }

    /// Hand a single-use owned temporary over to an owning position (it is no longer dropped).
    fn adopt_temp(&mut self, name: &str) -> bool {
        if !self.temps.remove(name) {
            return false;
        }
        self.owned.retain(|(_, l, _)| l != name);
        true
    }

    // @sace-calls hoist_owned
    // @sace-calls lowered_ends
    // @sace-calls whole
    // @sace-calls read_local
    /// Park an owning sibling (a constructor field, array element or `take` argument already
    /// made owned) in an owned `$sib` slot as soon as it is lowered, so a `try` / `return` /
    /// `break` / `continue` taken by a *later* sibling drops it. [`Self::adopt_siblings`] hands
    /// every slot to the node right before it is built.
    pub(super) fn hold_sibling(&mut self, v: MirExpr, held: &mut Vec<String>) -> MirExpr {
        if !self.owning(&v.ty) || matches!(v.kind, MirExprKind::Zero) || lowered_ends(&self.pre) {
            return v;
        }
        let name = self.fresh("$sib");
        let ty = v.ty.clone();
        self.hoist_owned(&name, &ty);
        self.pre.push(MirStmt::Assign { place: whole(&name, &ty), value: v });
        held.push(name.clone());
        read_local(&name, &ty)
    }

    /// The node consuming the `held` sibling slots is built: they are no longer dropped here.
    pub(super) fn adopt_siblings(&mut self, held: &[String]) {
        self.owned.retain(|(_, l, _)| !held.contains(l));
    }

    // @sace-calls hoist_owned
    // @sace-calls is_borrowed
    // @sace-calls whole
    /// The statement binding spill temporary `name` to `value`. A *borrowed* owning value is
    /// deep-cloned into an owned temporary (dropped with the scope), so a later sibling that
    /// mutates or frees the source (`f(xs, g(edit xs))`) cannot leave the snapshot dangling.
    pub(super) fn spill_stmt(&mut self, name: &str, value: MirExpr) -> MirStmt {
        let ty = value.ty.clone();
        if self.owning(&ty) && is_borrowed(&value) {
            self.hoist_owned(name, &ty);
            let clone = MirExpr::new(ty.clone(), MirExprKind::DeepClone(Box::new(value)));
            return MirStmt::Assign { place: whole(name, &ty), value: clone };
        }
        MirStmt::Let { name: name.to_string(), ty, value }
    }

    // @sace-calls hoist_owned
    // @sace-calls whole
    // @sace-calls read_local
    /// Move owned local `name` into a fresh single-use temporary and zero the source.
    pub(super) fn move_local(&mut self, name: &str, ty: &MirType) -> MirExpr {
        let mv = self.fresh("$mv");
        self.hoist_owned(&mv, ty);
        self.temps.insert(mv.clone());
        self.pre.push(MirStmt::Assign { place: whole(&mv, ty), value: read_local(name, ty) });
        self.pre.push(MirStmt::Assign { place: whole(name, ty), value: MirExpr::new(ty.clone(), MirExprKind::Zero) });
        read_local(&mv, ty)
    }

    // @sace-calls is_borrowed
    // @sace-calls adopt_temp
    // @sace-calls is_owned
    // @sace-calls move_local
    /// `v` as an owned value for an owning position: borrowed values are deep-cloned, except
    /// single-use temporaries and the overwritten local of the current assignment (moved).
    pub(super) fn owned_value(&mut self, v: MirExpr) -> MirExpr {
        if !self.owning(&v.ty) || !is_borrowed(&v) {
            return v;
        }
        if let MirExprKind::Local(name) = &v.kind {
            let name = name.clone();
            if self.adopt_temp(&name) {
                return v;
            }
            if self.move_candidate.as_deref() == Some(name.as_str()) && self.is_owned(&name) {
                self.move_candidate = None;
                let moved = self.move_local(&name, &v.ty);
                return self.owned_value(moved);
            }
        }
        MirExpr::new(v.ty.clone(), MirExprKind::DeepClone(Box::new(v)))
    }

    // @sace-calls hoist_owned
    /// `v` in a read position: a fresh owning value is parked in an owned temporary (dropped
    /// with the current scope); anything else is returned unchanged.
    pub(super) fn read_value(&mut self, v: MirExpr) -> MirExpr {
        if !self.owning(&v.ty) || is_borrowed(&v) || matches!(v.kind, MirExprKind::Zero) {
            return v;
        }
        let name = self.fresh("$own");
        self.hoist_owned(&name, &v.ty);
        let ty = v.ty.clone();
        self.pre.push(MirStmt::Assign { place: whole(&name, &ty), value: v });
        read_local(&name, &ty)
    }

    /// Lower a call argument; `take x` of an owned local moves it out of `x`.
    pub(super) fn arg_value(&mut self, arg: &CallArg, hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        let v = self.lower_expr(&arg.expr, hint)?;
        if arg.mode == ParamMode::Take
            && let MirExprKind::Local(name) = &v.kind
            && self.owning(&v.ty)
            && self.is_owned(name)
        {
            let name = name.clone();
            return Ok(self.move_local(&name, &v.ty));
        }
        Ok(v)
    }

    /// `e` (already lowered to `v`) as the value leaving scopes deeper than `base`: a plain
    /// owned local declared there is moved (its last use), anything else is `owned_value`.
    pub(super) fn last_use(&mut self, e: &Expr, v: MirExpr, base: usize) -> MirExpr {
        if let (Expr::Var(..), MirExprKind::Local(name)) = (e, &v.kind)
            && self.owning(&v.ty)
            && self.owned.iter().any(|(d, l, _)| l == name && *d > base)
        {
            let name = name.clone();
            let moved = self.move_local(&name, &v.ty);
            return self.owned_value(moved);
        }
        self.owned_value(v)
    }

    /// Bind `v` to an unowned temporary in `out` so it is computed before pending drops
    /// (constants and compiler temporaries are already independent of them).
    pub(super) fn park(&mut self, base: &str, v: MirExpr, out: &mut Vec<MirStmt>) -> MirExpr {
        let constant = matches!(v.kind, MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero);
        if constant || matches!(&v.kind, MirExprKind::Local(n) if n.starts_with('$')) {
            return v;
        }
        let name = self.fresh(base);
        let ty = v.ty.clone();
        out.push(MirStmt::Let { name: name.clone(), ty: ty.clone(), value: v });
        read_local(&name, &ty)
    }

    // @sace-calls flush
    // @sace-calls lowered_ends
    // @sace-calls last_use
    // @sace-calls park
    // @sace-calls drops_above
    /// `return [value]`: the value (moved when it is a local), every owned local dropped, then
    /// the `ensures` checks over `result`.
    pub(super) fn lower_return(&mut self, value: Option<&Expr>, out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        let ret = self.ret.clone();
        let mark = self.owned.len();
        let val = match value {
            Some(e) => {
                let v = self.typed(e, &ret, "return")?;
                Some(self.last_use(e, v, 0))
            }
            None => None,
        };
        self.flush(out);
        if lowered_ends(out) {
            self.owned.truncate(mark.min(self.owned.len()));
            return Ok(());
        }
        if !self.decl.contracts.iter().any(|c| matches!(c, ContractClause::Ensures(..))) {
            let drops = self.drops_above(0);
            let val = match val {
                Some(v) if !drops.is_empty() => Some(self.park("$ret", v, out)),
                other => other,
            };
            out.extend(drops);
            out.push(MirStmt::Return(val));
            self.owned.truncate(mark.min(self.owned.len()));
            return Ok(());
        }
        let result = val.or_else(|| (!ret.is_aggregate()).then(|| MirExpr::new(ret.clone(), MirExprKind::Zero)));
        let binding = result.map(|value| {
            let name = self.fresh("result");
            out.push(MirStmt::Let { name: name.clone(), ty: ret.clone(), value });
            name
        });
        let mut scope = self.params.clone();
        if let Some(name) = &binding {
            scope.insert("result".to_string(), (name.clone(), ret.clone()));
        }
        let saved = std::mem::replace(&mut self.scopes, vec![scope]);
        let decl = self.decl;
        let mut res = Ok(());
        for clause in &decl.contracts {
            if let ContractClause::Ensures(e, _) = clause {
                match self.lower_expr(e, Some(&MirType::Bool)) {
                    Ok(cond) => {
                        self.flush(out);
                        out.push(MirStmt::TrapIf { cond: not(cond), code: TRAP_CONTRACT });
                    }
                    Err(err) => res = Err(err),
                }
            }
        }
        self.scopes = saved;
        res?;
        out.extend(self.drops_above(0));
        self.owned.truncate(mark.min(self.owned.len()));
        out.push(MirStmt::Return(binding.map(|n| MirExpr::new(ret, MirExprKind::Local(n)))));
        Ok(())
    }
}
