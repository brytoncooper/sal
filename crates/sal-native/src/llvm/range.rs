//! Sound integer interval analysis for LLVM IR check elision.
//!
//! An [`IntRange`] `[lo, hi]` over-approximates, in exact `i128` arithmetic, every value an
//! integer expression can hold on a path that has not trapped. A local missing from a
//! [`RangeEnv`] is unconstrained (its full type range), so a join keeps only the locals both
//! sides know. Every checked SAL operation either produces an in-range value or traps, so a
//! result range may be clamped to its type. The rules that keep the facts sound:
//!
//! * locals whose address escapes (`edit` call arguments, `arraySet`, `Drop`) are never tracked;
//! * a loop head forgets every local written anywhere in its body (and nested `for` variables);
//! * function return ranges start from "unknown" for every callee and are refined by a few
//!   descending passes, each sound on its own (recursion included);
//! * falling off the end of a function, or a bare `return`, contributes the zero return value.

use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirArg, MirArm, MirExpr, MirExprKind, MirModule, MirPattern, MirPlace, MirStmt, MirType};
use std::collections::{BTreeMap, BTreeSet};

/// Known integer ranges of locals; an absent local may hold any value of its type.
pub(super) type RangeEnv = BTreeMap<String, IntRange>;

/// Closed mathematical integer interval `[lo, hi]` with `lo <= hi`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct IntRange {
    pub lo: i128,
    pub hi: i128,
}

impl IntRange {
    pub(super) const fn exact(v: i128) -> Self {
        Self { lo: v, hi: v }
    }

    pub(super) const fn full(w: IntWidth) -> Self {
        Self { lo: w.min_val(), hi: w.max_val() }
    }

    pub(super) fn join(self, other: Self) -> Self {
        Self { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }

    /// `self` restricted to the values of `w` (`full(w)` when disjoint: such a path always traps).
    pub(super) fn clamp(self, w: IntWidth) -> Self {
        let (lo, hi) = (self.lo.max(w.min_val()), self.hi.min(w.max_val()));
        if lo <= hi { Self { lo, hi } } else { Self::full(w) }
    }

    pub(super) const fn fits(self, w: IntWidth) -> bool {
        self.lo >= w.min_val() && self.hi <= w.max_val()
    }

    pub(super) const fn contains(self, v: i128) -> bool {
        self.lo <= v && v <= self.hi
    }

    pub(super) fn max_abs(self) -> Option<i128> {
        Some(self.lo.checked_abs()?.max(self.hi.checked_abs()?))
    }

    fn mul(self, rhs: Self) -> Option<Self> {
        let corners = [
            self.lo.checked_mul(rhs.lo)?,
            self.lo.checked_mul(rhs.hi)?,
            self.hi.checked_mul(rhs.lo)?,
            self.hi.checked_mul(rhs.hi)?,
        ];
        let lo = corners.iter().copied().min()?;
        let hi = corners.iter().copied().max()?;
        Some(Self { lo, hi })
    }
}

/// `[0, 2^k - 1]` for the smallest `k` covering non-negative `v`: every `|` / `^` of values
/// in `[0, v]` stays below the next power of two.
fn ll_ones_cover(v: i128) -> i128 {
    let bits = 128 - v.max(0).leading_zeros();
    if bits >= 127 { i128::MAX } else { (1_i128 << bits) - 1 }
}

/// Truncating remainder (sign of the dividend, `|result| <= min(|l|, |divisor| - 1)`) by a
/// divisor of magnitude at most `m + 1`; a non-negative dividend below the divisor is itself.
fn ll_rem_range(l: IntRange, m: i128, min_divisor: i128) -> IntRange {
    if l.lo >= 0 && l.hi < min_divisor {
        return l;
    }
    let lo = if l.lo >= 0 { 0 } else { l.lo.max(-m) };
    let hi = if l.hi <= 0 { 0 } else { l.hi.min(m) };
    IntRange { lo, hi }
}

// @sace-calls mul
// @sace-calls ll_ones_cover
// @sace-calls ll_rem_range
/// Exact range of `op` on operands in `l` / `r`, *before* any overflow check (`None`: unknown).
/// `Div` is only modelled where truncating, flooring, and Euclidean semantics agree
/// (non-negative dividend, positive divisor); `%` truncates like every backend (the result
/// takes the dividend's sign), and `>>` is arithmetic on the exact value (logical for the
/// always non-negative unsigned types), monotone in the value and toward `0` / `-1` in the
/// count. Bitwise `&` / `|` / `^` never overflow.
pub(super) fn binop_range(op: BinOp, l: IntRange, r: IntRange) -> Option<IntRange> {
    match op {
        BinOp::Add => Some(IntRange { lo: l.lo.checked_add(r.lo)?, hi: l.hi.checked_add(r.hi)? }),
        BinOp::Sub => Some(IntRange { lo: l.lo.checked_sub(r.hi)?, hi: l.hi.checked_sub(r.lo)? }),
        BinOp::Mul => l.mul(r),
        BinOp::Div if l.lo >= 0 && r.lo >= 1 => Some(IntRange { lo: l.lo / r.hi, hi: l.hi / r.lo }),
        BinOp::Rem if r.lo >= 1 => Some(ll_rem_range(l, r.hi - 1, r.lo)),
        BinOp::Rem if r.hi <= -1 => Some(ll_rem_range(l, r.lo.checked_neg()? - 1, r.hi.checked_neg()?)),
        BinOp::BitAnd => match (l.lo >= 0, r.lo >= 0) {
            (true, true) => Some(IntRange { lo: 0, hi: l.hi.min(r.hi) }),
            (true, false) => Some(IntRange { lo: 0, hi: l.hi }),
            (false, true) => Some(IntRange { lo: 0, hi: r.hi }),
            (false, false) => None,
        },
        BinOp::BitOr if l.lo >= 0 && r.lo >= 0 => Some(IntRange { lo: l.lo.max(r.lo), hi: ll_ones_cover(l.hi.max(r.hi)) }),
        BinOp::BitXor if l.lo >= 0 && r.lo >= 0 => Some(IntRange { lo: 0, hi: ll_ones_cover(l.hi.max(r.hi)) }),
        BinOp::Shr if r.lo >= 0 => {
            let (few, many) = (r.lo.min(127), r.hi.min(127));
            let lo = if l.lo >= 0 { l.lo >> many } else { l.lo >> few };
            let hi = if l.hi >= 0 { l.hi >> few } else { l.hi >> many };
            Some(IntRange { lo, hi })
        }
        _ => None,
    }
}

/// One use of a local reached by [`range_visit_expr`] / [`range_visit_stmts`].
#[derive(Clone, Copy)]
pub(super) enum Touch<'m> {
    /// An expression node (every sub-expression is visited).
    Read(&'m MirExpr),
    /// A place passed by address (`edit` argument, `arraySet`, `Drop`): may be overwritten.
    Escape(&'m MirPlace),
    /// The target of an `Assign`.
    Write(&'m MirPlace),
}

/// Calls `f` on `e`, on every nested sub-expression, and on every `edit` place argument.
pub(super) fn range_visit_expr<'m>(e: &'m MirExpr, f: &mut dyn FnMut(Touch<'m>)) {
    f(Touch::Read(e));
    match &e.kind {
        MirExprKind::Field { base: x, .. }
        | MirExprKind::Unary { operand: x, .. }
        | MirExprKind::Cast(x)
        | MirExprKind::PopCount(x)
        | MirExprKind::OwnNew(x)
        | MirExprKind::Unbox { boxed: x, .. }
        | MirExprKind::DeepClone(x) => range_visit_expr(x, f),
        MirExprKind::Binary { lhs: a, rhs: b, .. }
        | MirExprKind::ArrayGet { array: a, index: b }
        | MirExprKind::Rotate { value: a, count: b, .. } => {
            range_visit_expr(a, f);
            range_visit_expr(b, f);
        }
        MirExprKind::Call { args, .. } => {
            for arg in args {
                match arg {
                    MirArg::Value(x) => range_visit_expr(x, f),
                    MirArg::Place(p) => f(Touch::Escape(p)),
                }
            }
        }
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => {
            for x in args {
                range_visit_expr(x, f);
            }
        }
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
            for (_, x) in fields {
                range_visit_expr(x, f);
            }
        }
        _ => {}
    }
}

/// Calls `f` on every expression, escaping place, and assignment target in `stmts` (recursively).
pub(super) fn range_visit_stmts<'m>(stmts: &'m [MirStmt], f: &mut dyn FnMut(Touch<'m>)) {
    for stmt in stmts {
        match stmt {
            MirStmt::Let { value: e, .. } | MirStmt::Expr(e) | MirStmt::TrapIf { cond: e, .. } | MirStmt::Return(Some(e)) => {
                range_visit_expr(e, f);
            }
            MirStmt::Assign { place, value } => {
                f(Touch::Write(place));
                range_visit_expr(value, f);
            }
            MirStmt::If { cond, then_body, else_body } => {
                range_visit_expr(cond, f);
                range_visit_stmts(then_body, f);
                range_visit_stmts(else_body, f);
            }
            MirStmt::While { cond, body } => {
                range_visit_expr(cond, f);
                range_visit_stmts(body, f);
            }
            MirStmt::ForRange { start, end, body, .. } => {
                range_visit_expr(start, f);
                range_visit_expr(end, f);
                range_visit_stmts(body, f);
            }
            MirStmt::Match { scrutinee, arms } => {
                range_visit_expr(scrutinee, f);
                for arm in arms {
                    range_visit_stmts(&arm.body, f);
                }
            }
            MirStmt::ArraySet { place, index, value } => {
                f(Touch::Escape(place));
                range_visit_expr(index, f);
                range_visit_expr(value, f);
            }
            MirStmt::Drop(place) => f(Touch::Escape(place)),
            MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) => {}
        }
    }
}

// @sace-calls range_visit_stmts
// @sace-calls collect_for_vars
/// Root locals of every `Assign` target and nested `for` variable in `stmts`.
pub(super) fn assigned_locals(stmts: &[MirStmt]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    range_visit_stmts(stmts, &mut |t| {
        if let Touch::Write(p) = t {
            out.insert(p.local.clone());
        }
    });
    collect_for_vars(stmts, &mut out);
    out
}

fn collect_for_vars(stmts: &[MirStmt], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            MirStmt::ForRange { var, body, .. } => {
                out.insert(var.clone());
                collect_for_vars(body, out);
            }
            MirStmt::While { body, .. } => collect_for_vars(body, out),
            MirStmt::If { then_body, else_body, .. } => {
                collect_for_vars(then_body, out);
                collect_for_vars(else_body, out);
            }
            MirStmt::Match { arms, .. } => arms.iter().for_each(|a| collect_for_vars(&a.body, out)),
            _ => {}
        }
    }
}

/// Forget (widen to unknown) every local in `names`.
pub(super) fn forget_locals(env: &mut RangeEnv, names: &BTreeSet<String>) {
    env.retain(|k, _| !names.contains(k));
}

// @sace-calls join
/// Control-flow join: the locals known on both sides, with the union of their ranges.
pub(super) fn join_env(a: &RangeEnv, b: &RangeEnv) -> RangeEnv {
    a.iter().filter_map(|(k, ra)| b.get(k).map(|rb| (k.clone(), ra.join(*rb)))).collect()
}

/// Per-function analysis context: callee return ranges and the untracked (escaping) locals.
pub(super) struct RangeCx<'a> {
    fns: &'a RangeEnv,
    escaped: BTreeSet<String>,
}

impl<'a> RangeCx<'a> {
    // @sace-calls range_visit_stmts
    pub(super) fn new(fns: &'a RangeEnv, body: &[MirStmt]) -> Self {
        let mut escaped = BTreeSet::new();
        range_visit_stmts(body, &mut |t| {
            if let Touch::Escape(p) = t {
                escaped.insert(p.local.clone());
            }
        });
        Self { fns, escaped }
    }

    pub(super) fn is_escaped(&self, name: &str) -> bool {
        self.escaped.contains(name)
    }

    // @sace-calls exact
    // @sace-calls full
    // @sace-calls clamp
    // @sace-calls binop_range
    /// Range of an integer-typed `e` under `env` (`None` for non-integer expressions).
    pub(super) fn eval(&self, e: &MirExpr, env: &RangeEnv) -> Option<IntRange> {
        let w = e.ty.int_width()?;
        let raw = match &e.kind {
            MirExprKind::Int(n) => Some(IntRange::exact(*n)),
            MirExprKind::Zero => Some(IntRange::exact(0)),
            MirExprKind::Local(name) => env.get(name).copied(),
            MirExprKind::Cast(inner) => self.eval(inner, env),
            MirExprKind::PopCount(x) => x.ty.int_width().map(|xw| IntRange { lo: 0, hi: i128::from(xw.bit_width()) }),
            MirExprKind::Call { callee, .. } => self.fns.get(callee).copied(),
            MirExprKind::Binary { op, lhs, rhs } => {
                self.eval(lhs, env).zip(self.eval(rhs, env)).and_then(|(l, r)| binop_range(*op, l, r))
            }
            _ => None,
        };
        Some(raw.map_or(IntRange::full(w), |r| r.clamp(w)))
    }

    // @sace-calls eval
    // @sace-calls clamp
    /// Strong update of local `name` of type `ty` to `value` (`None`: unknown).
    pub(super) fn bind(&self, env: &mut RangeEnv, name: &str, ty: &MirType, value: Option<&MirExpr>) {
        let known = match (ty, value) {
            (MirType::Int(w), Some(v)) if !self.escaped.contains(name) => self.eval(v, env).map(|r| r.clamp(*w)),
            _ => None,
        };
        match known {
            Some(r) => env.insert(name.to_string(), r),
            None => env.remove(name),
        };
    }

    // @sace-calls bind
    /// Effect of `place = value`.
    pub(super) fn assign(&self, env: &mut RangeEnv, place: &MirPlace, value: &MirExpr) {
        if place.fields.is_empty() {
            self.bind(env, &place.local, &place.ty, Some(value));
        } else {
            env.remove(&place.local);
        }
    }

    // @sace-calls walk_stmt
    /// Abstractly executes `stmts`, joining return ranges into `ret`; `false` if no path falls through.
    pub(super) fn walk(&self, stmts: &[MirStmt], env: &mut RangeEnv, ret: &mut Option<IntRange>) -> bool {
        stmts.iter().all(|s| self.walk_stmt(s, env, ret))
    }

    // @sace-calls bind
    // @sace-calls assign
    // @sace-calls forget_locals
    // @sace-calls assigned_locals
    // @sace-calls join_env
    // @sace-calls eval
    // @sace-calls exact
    // @sace-calls join
    // @sace-calls walk_match
    // @sace-calls refine_on_edge
    fn walk_stmt(&self, stmt: &MirStmt, env: &mut RangeEnv, ret: &mut Option<IntRange>) -> bool {
        match stmt {
            MirStmt::Let { name, ty, value } => self.bind(env, name, ty, Some(value)),
            MirStmt::Assign { place, value } => self.assign(env, place, value),
            MirStmt::If { cond, then_body, else_body } => {
                let mut t = env.clone();
                self.refine_on_edge(cond, true, &mut t);
                self.refine_on_edge(cond, false, env);
                let falls_t = self.walk(then_body, &mut t, ret);
                let falls_e = self.walk(else_body, env, ret);
                match (falls_t, falls_e) {
                    (true, true) => *env = join_env(&t, env),
                    (true, false) => *env = t,
                    (false, true) => {}
                    (false, false) => return false,
                }
            }
            MirStmt::Match { arms, .. } => return self.walk_match(arms, env, ret),
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => {
                forget_locals(env, &assigned_locals(std::slice::from_ref(stmt)));
                let mut inner = env.clone();
                if let MirStmt::While { cond, .. } = stmt {
                    self.refine_on_edge(cond, true, &mut inner);
                }
                self.walk(body, &mut inner, ret);
            }
            MirStmt::TrapIf { cond, .. } => self.refine_on_edge(cond, false, env),
            MirStmt::Break | MirStmt::Continue => return false,
            MirStmt::Return(value) => {
                let r = value.as_ref().map_or(Some(IntRange::exact(0)), |v| self.eval(v, env));
                if let Some(r) = r {
                    *ret = Some(ret.map_or(r, |cur| cur.join(r)));
                }
                return false;
            }
            _ => {}
        }
        true
    }

    // @sace-calls forget_bindings
    // @sace-calls join_env
    // @sace-calls walk
    fn walk_match(&self, arms: &[MirArm], env: &mut RangeEnv, ret: &mut Option<IntRange>) -> bool {
        let covered = arms.iter().any(|a| a.pattern == MirPattern::Wildcard);
        let mut out = (!covered).then(|| env.clone());
        for arm in arms {
            let mut a = env.clone();
            forget_bindings(&mut a, arm);
            if self.walk(&arm.body, &mut a, ret) {
                out = Some(out.map_or_else(|| a.clone(), |o| join_env(&o, &a)));
            }
        }
        let Some(o) = out else { return false };
        *env = o;
        true
    }
}

/// Forget the payload locals bound by `arm` (they are fresh copies of unknown fields).
pub(super) fn forget_bindings(env: &mut RangeEnv, arm: &MirArm) {
    if let MirPattern::Variant { bindings, .. } = &arm.pattern {
        for b in bindings {
            env.remove(&b.local);
        }
    }
}

// @sace-calls new
// @sace-calls exact
// @sace-calls join
// @sace-calls full
// @sace-calls clamp
// @sace-calls walk
/// Sound return ranges of every integer-returning function in `mir`.
pub(super) fn module_fn_ranges(mir: &MirModule) -> RangeEnv {
    let mut fns = RangeEnv::new();
    for _ in 0..3 {
        let mut next = RangeEnv::new();
        for f in &mir.functions {
            let MirType::Int(w) = f.ret else { continue };
            let cx = RangeCx::new(&fns, &f.body);
            let mut ret = None;
            if cx.walk(&f.body, &mut RangeEnv::new(), &mut ret) {
                ret = Some(ret.map_or(IntRange::exact(0), |r: IntRange| r.join(IntRange::exact(0))));
            }
            next.insert(f.name.clone(), ret.map_or(IntRange::full(w), |r| r.clamp(w)));
        }
        if next == fns {
            break;
        }
        fns = next;
    }
    fns
}
