//! Field-path MVS aliasing between the arguments of one call.
//!
//! Each argument accesses a place path (`bank`, `bank.low`, ...). Two accesses
//! conflict iff one path is a segment-prefix of (or equal to) the other and at
//! least one of them is `edit` or `take`. `take` only moves whole variables, so
//! `edit bank.low, edit bank.high` is allowed while `edit bank.low, read bank`
//! and `take bank, read bank.high` are rejected.

use super::FnChecker;
use super::branch_expr::walk_branch_expr;
use super::calls::CallAliasTracker;
use crate::ast::{CallArg, Expr, ParamMode, Stmt};

/// One argument's access to a variable or dotted field path.
pub(super) struct PlaceAccess {
    path: Vec<String>,
    mode: ParamMode,
}

impl PlaceAccess {
    fn overlaps(&self, other: &Self) -> bool {
        self.path.iter().zip(&other.path).all(|(a, b)| a == b)
    }

    // @sace-calls overlaps
    fn conflicts_with(&self, other: &Self) -> bool {
        self.overlaps(other) && (self.mode != ParamMode::Read || other.mode != ParamMode::Read)
    }
}

fn place_of(expr: &Expr) -> Option<Vec<String>> {
    expr.place_path().map(|path| path.into_iter().map(str::to_string).collect())
}

/// Place paths an expression reads and writes. Reads are the maximal place
/// sub-expressions (`s.a` in `f(s.a)`); writes are nested `edit` arguments of calls and
/// assignment targets inside `if` / `match` branch expressions.
#[derive(Default)]
struct PlaceUses {
    reads: Vec<Vec<String>>,
    writes: Vec<Vec<String>>,
}

impl PlaceUses {
    // @sace-calls walk_branch_expr, place_of, collect_arg
    fn collect(&mut self, expr: &Expr) {
        if let Some(path) = place_of(expr) {
            self.reads.push(path);
            return;
        }
        match expr {
            // @sace-calls collect_arg
            Expr::Call { args, .. } => {
                for arg in args {
                    self.collect_arg(arg);
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.collect(receiver);
                for arg in args {
                    self.collect_arg(arg);
                }
            }
            Expr::If { .. } | Expr::Match { .. } | Expr::ArrayLit { .. } => {
                let mut targets = Vec::new();
                let mut nested = Self::default();
                walk_branch_expr(
                    expr,
                    &mut |stmt| {
                        if let Stmt::Assign { target, .. } = stmt
                            && let Some(path) = place_of(target)
                        {
                            targets.push(path);
                        }
                    },
                    &mut |sub| nested.collect(sub),
                );
                self.writes.extend(targets);
                self.reads.extend(nested.reads);
                self.writes.extend(nested.writes);
            }
            Expr::FieldAccess { base: inner, .. }
            | Expr::UnitWrap { expr: inner, .. }
            | Expr::Cast { expr: inner, .. }
            | Expr::Unary { expr: inner, .. }
            | Expr::Old { expr: inner, .. }
            | Expr::Try { expr: inner, .. } => self.collect(inner),
            Expr::Binary { lhs, rhs, .. } => {
                self.collect(lhs);
                self.collect(rhs);
            }
            Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => {}
        }
    }

    fn collect_arg(&mut self, arg: &CallArg) {
        match place_of(&arg.expr) {
            Some(path) if arg.mode == ParamMode::Edit => self.writes.push(path),
            _ => self.collect(&arg.expr),
        }
    }
}

/// The accesses one argument makes. Non-place expressions read every place they mention
/// and `edit` every place they write (nested `edit` arguments, branch assignments).
// @sace-calls collect
fn arg_accesses(
    checker: &mut FnChecker<'_>,
    arg: &CallArg,
    mode: ParamMode,
) -> Vec<PlaceAccess> {
    match place_of(&arg.expr) {
        Some(mut path) if mode == ParamMode::Take && path.len() > 1 => {
            let dotted = path.join(".");
            path.truncate(1);
            checker.push(
                arg.span,
                format!("cannot `take` field path `{dotted}`: `take` moves a whole variable"),
                Some(format!("pass `take {}` or copy the field with `read`", path.join("."))),
            );
            vec![PlaceAccess { path, mode }]
        }
        Some(path) => vec![PlaceAccess { path, mode }],
        None => {
            let mut uses = PlaceUses::default();
            uses.collect(&arg.expr);
            let writes = uses.writes.into_iter().map(|path| (path, ParamMode::Edit));
            let reads = uses.reads.into_iter().map(|path| (path, ParamMode::Read));
            writes
                .chain(reads)
                .filter(|(path, _)| path.first().is_some_and(|root| checker.locals.contains_key(root)))
                .map(|(path, mode)| PlaceAccess { path, mode })
                .collect()
        }
    }
}

fn conflict_message(next: &PlaceAccess, prev: &PlaceAccess, sig_name: &str) -> String {
    let name = next.path.join(".");
    let prefix = "MVS aliasing violation";
    match (next.mode, prev.mode) {
        (ParamMode::Edit, _) => format!(
            "{prefix}: `{name}` cannot be passed as `edit` while also accessed in the same call to `{sig_name}`"
        ),
        (ParamMode::Take, _) => format!(
            "{prefix}: `{name}` cannot be moved via `take` while also accessed in the same call"
        ),
        (ParamMode::Read, ParamMode::Take) => format!(
            "{prefix}: `{name}` cannot be passed as `read` while moved via `take` in the same call"
        ),
        (ParamMode::Read, _) => format!(
            "{prefix}: `{name}` cannot be passed as `read` while exclusively borrowed via `edit` in the same call"
        ),
    }
}

/// Records `arg`'s accesses and reports overlaps with earlier arguments of the same call.
// @sace-calls arg_accesses
// @sace-calls conflict_message
// @sace-calls conflicts_with
pub(super) fn record_arg_access(
    checker: &mut FnChecker<'_>,
    sig_name: &str,
    arg: &CallArg,
    mode: ParamMode,
    tracker: &mut CallAliasTracker,
) {
    let accesses = arg_accesses(checker, arg, mode);
    for next in &accesses {
        if let Some(prev) = tracker.accesses.iter().find(|prev| prev.conflicts_with(next)) {
            let message = conflict_message(next, prev, sig_name);
            checker.push(arg.span, message, None);
        }
    }
    for access in &accesses {
        if let Some(root) = access.path.first() {
            tracker.all_roots.insert(root.clone());
            if access.mode == ParamMode::Take {
                tracker.taken_roots.insert(root.clone());
            }
        }
    }
    tracker.accesses.extend(accesses);
}
