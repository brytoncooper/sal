//! Loop-preheader versioning of `ForRange` accumulators and definite initialization of `$br`
//! branch temporaries.
//!
//! **Versioning.** For `for v in start..end` whose body has no nested loop, a local `acc`
//! written exactly once per iteration, by a top-level `acc = acc ± d1 ± d2 ...` (directly or
//! through earlier top-level `let` temporaries) with every `|di|` bounded independently of
//! `acc`, moves by at most `step` per iteration. With at most `n = end_max - start.lo`
//! iterations, `acc` stays within `init ± n * step` at every point of the body. `end_max` is
//! chosen so that `init ± (n + 1) * step` still fits the type, so the body is emitted a second
//! time with these facts, behind a runtime `end <= end_max` guard; any larger `end` (up to
//! `Int::MAX`) runs the original fully-checked loop, which still traps on overflow.
//!
//! **Definite initialization.** A `let $br = Zero` store is dead when every path through the
//! rest of its block overwrites the whole local, or leaves the block (`return` / `break` /
//! `continue`), before any read of it. A `match` without a wildcard only counts as covering
//! every path when it lists every `Bool` / choice tag (the emitter then routes the default
//! to `unreachable`), and a loop body may run zero times.

use super::range::{IntRange, RangeCx, RangeEnv, Touch, assigned_locals, forget_locals, range_visit_expr, range_visit_stmts};
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirArm, MirExpr, MirExprKind, MirModule, MirPattern, MirStmt, MirType};
use std::collections::BTreeMap;

/// Largest loop body (in statements, recursively) that is duplicated for a fast version.
const MAX_VERSIONED_STMTS: usize = 48;

/// Proved-safe fast version of `for v in start..end`: valid whenever the runtime `end <= end_max`.
pub(super) struct ForFastPlan {
    pub end_max: i128,
    pub env: RangeEnv,
}

/// A bounded accumulator: `(local, type width, range on loop entry, max |change| per iteration)`.
type Accumulator = (String, IntWidth, IntRange, i128);

fn versioned_stmt_count(stmts: &[MirStmt]) -> Option<usize> {
    let mut n = 0usize;
    for stmt in stmts {
        n += 1 + match stmt {
            MirStmt::While { .. } | MirStmt::ForRange { .. } => return None,
            MirStmt::If { then_body, else_body, .. } => versioned_stmt_count(then_body)? + versioned_stmt_count(else_body)?,
            MirStmt::Match { arms, .. } => arms.iter().map(|a| versioned_stmt_count(&a.body)).sum::<Option<usize>>()?,
            _ => 0,
        };
    }
    Some(n)
}

// @sace-calls versioned_stmt_count
// @sace-calls assigned_locals
// @sace-calls is_escaped
// @sace-calls forget_locals
// @sace-calls bounded_accumulators
/// Plan a guarded fast version of `for var in start..end` (`w` is the induction type, `start`
/// the range of the start bound, `entry` the facts on loop entry); `None` when nothing is gained.
pub(super) fn plan_for_fast_path(
    cx: &RangeCx<'_>,
    var: &str,
    w: IntWidth,
    start: IntRange,
    body: &[MirStmt],
    entry: &RangeEnv,
) -> Option<ForFastPlan> {
    if versioned_stmt_count(body)? > MAX_VERSIONED_STMTS {
        return None;
    }
    let assigned = assigned_locals(body);
    let var_max = w.max_val() - 1;
    if assigned.contains(var) || cx.is_escaped(var) || start.lo > var_max {
        return None;
    }
    let mut head = entry.clone();
    forget_locals(&mut head, &assigned);
    head.insert(var.to_string(), IntRange { lo: start.lo, hi: var_max });
    // Iterations after which `init ± (n + 1) * step` still fits; accumulators that cannot
    // take even one proved step are left unknown (their adds stay checked).
    let safe_iters = |(_, aw, init, step): &Accumulator| ((aw.max_val() - init.hi) / step).min((init.lo - aw.min_val()) / step) - 1;
    let mut accs = bounded_accumulators(cx, body, &head, entry);
    accs.retain(|a| safe_iters(a) >= 1);
    let iters = accs.iter().map(safe_iters).fold(w.max_val() - start.lo, i128::min);
    if accs.is_empty() || iters < 1 {
        return None;
    }
    let end_max = start.lo + iters;
    let mut env = head;
    env.insert(var.to_string(), IntRange { lo: start.lo, hi: end_max - 1 });
    for (name, _, init, step) in accs {
        let span = iters.checked_mul(step)?;
        env.insert(name, IntRange { lo: init.lo - span, hi: init.hi + span });
    }
    Some(ForFastPlan { end_max, env })
}

// @sace-calls range_visit_stmts
// @sace-calls assigned_locals
// @sace-calls is_escaped
// @sace-calls walk
// @sace-calls fits
// @sace-calls chain_step
/// Bounded accumulators of a loop body, found by abstractly executing its top-level statements
/// from `head` (every body-written local unknown, so no bound can depend on an accumulator).
fn bounded_accumulators(cx: &RangeCx<'_>, body: &[MirStmt], head: &RangeEnv, entry: &RangeEnv) -> Vec<Accumulator> {
    let mut writes: BTreeMap<String, usize> = BTreeMap::new();
    range_visit_stmts(body, &mut |t| {
        if let Touch::Write(p) = t {
            *writes.entry(p.local.clone()).or_insert(0) += 1;
        }
    });
    let assigned = assigned_locals(body);
    let candidate = |name: &str| writes.get(name) == Some(&1) && !cx.is_escaped(name) && entry.contains_key(name);
    let mut sim = head.clone();
    let mut chains: BTreeMap<String, (String, i128)> = BTreeMap::new();
    let mut out = Vec::new();
    for stmt in body {
        match stmt {
            MirStmt::Let { name, value, .. } if !assigned.contains(name) && !cx.is_escaped(name) => {
                if let Some(c) = chain_step(cx, value, &sim, &chains, &candidate) {
                    chains.insert(name.clone(), c);
                }
            }
            MirStmt::Assign { place, value } if place.fields.is_empty() && candidate(&place.local) => {
                if let (Some((acc, step)), MirType::Int(aw), Some(init)) =
                    (chain_step(cx, value, &sim, &chains, &candidate), &place.ty, entry.get(&place.local))
                    && acc == place.local
                    && init.fits(*aw)
                {
                    out.push((acc, *aw, *init, step.max(1)));
                }
            }
            _ => {}
        }
        if !cx.walk(std::slice::from_ref(stmt), &mut sim, &mut None) {
            break;
        }
    }
    out
}

// @sace-calls eval
// @sace-calls max_abs
/// `(acc, step)` when `e` equals `acc`'s value at iteration start plus terms whose absolute
/// values sum to at most `step`.
fn chain_step(
    cx: &RangeCx<'_>,
    e: &MirExpr,
    env: &RangeEnv,
    chains: &BTreeMap<String, (String, i128)>,
    candidate: &dyn Fn(&str) -> bool,
) -> Option<(String, i128)> {
    let (base, delta) = match &e.kind {
        MirExprKind::Local(n) if candidate(n) => return Some((n.clone(), 0)),
        MirExprKind::Local(n) => return chains.get(n).cloned(),
        MirExprKind::Binary { op: BinOp::Add, lhs, rhs } => match chain_step(cx, lhs, env, chains, candidate) {
            Some(c) => (c, rhs),
            None => (chain_step(cx, rhs, env, chains, candidate)?, lhs),
        },
        MirExprKind::Binary { op: BinOp::Sub, lhs, rhs } => (chain_step(cx, lhs, env, chains, candidate)?, rhs),
        _ => return None,
    };
    let d = cx.eval(delta, env)?.max_abs()?;
    Some((base.0, base.1.checked_add(d)?))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Init {
    /// Every path wrote the local (or left the block) before reading it.
    Done,
    /// Some path may continue with the local still unwritten; nothing read it yet.
    Clean,
    /// Some path may read the local before writing it.
    Read,
}

const fn init_join(a: Init, b: Init) -> Init {
    match (a, b) {
        (Init::Read, _) | (_, Init::Read) => Init::Read,
        (Init::Done, Init::Done) => Init::Done,
        _ => Init::Clean,
    }
}

// @sace-calls range_visit_expr
fn reads_local(e: &MirExpr, name: &str) -> bool {
    let mut hit = false;
    range_visit_expr(e, &mut |t| match t {
        Touch::Read(x) => hit |= matches!(&x.kind, MirExprKind::Local(n) if n == name),
        Touch::Escape(p) | Touch::Write(p) => hit |= p.local == name,
    });
    hit
}

// @sace-calls init_block
/// `true` when the `Zero` store of `let name = Zero` is dead: every path through `rest` (the
/// statements after it in its block) writes the whole local or leaves before reading it.
pub(super) fn zero_store_is_dead(mir: &MirModule, name: &str, rest: &[MirStmt]) -> bool {
    init_block(mir, name, rest) == Init::Done
}

// @sace-calls init_stmt
fn init_block(mir: &MirModule, name: &str, stmts: &[MirStmt]) -> Init {
    for stmt in stmts {
        match init_stmt(mir, name, stmt) {
            Init::Clean => {}
            done_or_read => return done_or_read,
        }
    }
    Init::Clean
}

// @sace-calls reads_local
// @sace-calls init_join
// @sace-calls init_block
// @sace-calls covers_all
fn init_stmt(mir: &MirModule, name: &str, stmt: &MirStmt) -> Init {
    let read_if = |hit: bool, then: Init| if hit { Init::Read } else { then };
    match stmt {
        MirStmt::Let { value: e, .. } | MirStmt::Expr(e) | MirStmt::TrapIf { cond: e, .. } => read_if(reads_local(e, name), Init::Clean),
        MirStmt::Return(Some(e)) => read_if(reads_local(e, name), Init::Done),
        MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue => Init::Done,
        MirStmt::Assign { place, value } => {
            let whole = place.local == name && place.fields.is_empty();
            read_if(reads_local(value, name) || (place.local == name && !whole), if whole { Init::Done } else { Init::Clean })
        }
        MirStmt::ArraySet { place, index, value } => {
            read_if(place.local == name || reads_local(index, name) || reads_local(value, name), Init::Clean)
        }
        MirStmt::Drop(place) => read_if(place.local == name, Init::Clean),
        MirStmt::If { cond, then_body, else_body } => {
            read_if(reads_local(cond, name), init_join(init_block(mir, name, then_body), init_block(mir, name, else_body)))
        }
        MirStmt::While { cond: head, body } | MirStmt::ForRange { start: head, body, .. } => {
            let bounds = reads_local(head, name) || matches!(stmt, MirStmt::ForRange { end, .. } if reads_local(end, name));
            read_if(bounds || init_block(mir, name, body) == Init::Read, Init::Clean)
        }
        MirStmt::Match { scrutinee, arms } => {
            let start = if covers_all(mir, &scrutinee.ty, arms) { Init::Done } else { Init::Clean };
            let arms_init = arms.iter().fold(start, |acc, arm| init_join(acc, init_block(mir, name, &arm.body)));
            read_if(reads_local(scrutinee, name), arms_init)
        }
    }
}

/// `true` if some arm of a `match` on `ty` runs for every scrutinee value.
fn covers_all(mir: &MirModule, ty: &MirType, arms: &[MirArm]) -> bool {
    let has = |tag: i128| {
        arms.iter().any(|a| match &a.pattern {
            MirPattern::Variant { tag: t, .. } => i128::from(*t) == tag,
            MirPattern::Bool(b) => i128::from(*b) == tag,
            _ => false,
        })
    };
    arms.iter().any(|a| a.pattern == MirPattern::Wildcard)
        || match ty {
            MirType::Bool => has(0) && has(1),
            MirType::Choice(c) => mir
                .choices
                .get(c)
                .is_some_and(|c| !c.variants.is_empty() && c.variants.iter().all(|v| has(i128::from(v.tag)))),
            _ => false,
        }
}
