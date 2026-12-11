//! `SAL-MIR` optimization passes: checked constant folding (never folds an overflowing,
//! dividing-by-zero, or out-of-range constant — those keep their runtime trap) and
//! reachable-symbol collection for `--entry` tree-shaking.

use super::verify::verify_mir;
use super::{
    MirArg, MirError, MirExpr, MirExprKind, MirExtern, MirFunction, MirModule, MirPattern, MirStmt,
    MirType,
};
use sal_core::ast::{BinOp, UnaryOp};
use std::collections::BTreeSet;

fn stmt_terminates(stmt: &MirStmt) -> bool {
    match stmt {
        MirStmt::Return(_) => true,
        MirStmt::If { then_body, else_body, .. } => block_terminates(then_body) && block_terminates(else_body),
        MirStmt::Match { arms, .. } => {
            arms.iter().any(|a| a.pattern == MirPattern::Wildcard) && arms.iter().all(|a| block_terminates(&a.body))
        }
        _ => false,
    }
}

// @sace-calls stmt_terminates
/// `true` if control never falls off the end of `stmts`.
pub(super) fn block_terminates(stmts: &[MirStmt]) -> bool {
    stmts.last().is_some_and(stmt_terminates)
}

fn const_truth(e: &MirExpr) -> Option<bool> {
    match e.kind {
        MirExprKind::Bool(b) => Some(b),
        MirExprKind::Int(n) => Some(n != 0),
        _ => None,
    }
}

// @sace-calls fold_stmt
/// Fold constant integer / float / bool operations and constant branches in place.
pub fn fold_constants(body: &mut Vec<MirStmt>) {
    for stmt in std::mem::take(body) {
        if block_terminates(body) {
            break;
        }
        fold_stmt(stmt, body);
    }
}

// @sace-calls fold_expr
fn fold_stmt(stmt: MirStmt, out: &mut Vec<MirStmt>) {
    match stmt {
        MirStmt::Let { name, ty, mut value } => {
            fold_expr(&mut value);
            out.push(MirStmt::Let { name, ty, value });
        }
        MirStmt::Assign { place, mut value } => {
            fold_expr(&mut value);
            out.push(MirStmt::Assign { place, value });
        }
        MirStmt::If { mut cond, mut then_body, mut else_body } => {
            fold_expr(&mut cond);
            fold_constants(&mut then_body);
            fold_constants(&mut else_body);
            match const_truth(&cond) {
                Some(true) => out.extend(then_body),
                Some(false) => out.extend(else_body),
                None => out.push(MirStmt::If { cond, then_body, else_body }),
            }
        }
        MirStmt::While { mut cond, mut body } => {
            fold_expr(&mut cond);
            fold_constants(&mut body);
            if const_truth(&cond) != Some(false) {
                out.push(MirStmt::While { cond, body });
            }
        }
        MirStmt::Match { mut scrutinee, mut arms } => {
            fold_expr(&mut scrutinee);
            for arm in &mut arms {
                fold_constants(&mut arm.body);
            }
            out.push(MirStmt::Match { scrutinee, arms });
        }
        MirStmt::TrapIf { mut cond, code } => {
            fold_expr(&mut cond);
            if const_truth(&cond) != Some(false) {
                out.push(MirStmt::TrapIf { cond, code });
            }
        }
        MirStmt::Return(mut value) => {
            if let Some(v) = &mut value {
                fold_expr(v);
            }
            out.push(MirStmt::Return(value));
        }
        MirStmt::Expr(mut e) => {
            fold_expr(&mut e);
            out.push(MirStmt::Expr(e));
        }
    }
}

// @sace-calls fold_binary
// @sace-calls fold_cast
// @sace-calls fold_unary
fn fold_expr(e: &mut MirExpr) {
    match &mut e.kind {
        MirExprKind::Field { base: inner, .. }
        | MirExprKind::Unary { operand: inner, .. }
        | MirExprKind::Cast(inner) => fold_expr(inner),
        MirExprKind::Binary { lhs, rhs, .. } => {
            fold_expr(lhs);
            fold_expr(rhs);
        }
        MirExprKind::Call { args, .. } => {
            for arg in args {
                if let MirArg::Value(v) = arg {
                    fold_expr(v);
                }
            }
        }
        MirExprKind::Runtime { args, .. } => args.iter_mut().for_each(fold_expr),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
            fields.iter_mut().for_each(|(_, v)| fold_expr(v));
        }
        _ => {}
    }
    let folded = match &e.kind {
        MirExprKind::Unary { op, operand } => fold_unary(*op, operand),
        MirExprKind::Binary { op, lhs, rhs } => fold_binary(*op, lhs, rhs),
        MirExprKind::Cast(inner) => fold_cast(inner, &e.ty),
        _ => None,
    };
    if let Some(kind) = folded {
        e.kind = kind;
    }
}

#[allow(clippy::cast_possible_truncation)]
fn round_f32(v: f64) -> f64 {
    f64::from(v as f32)
}

fn fold_unary(op: UnaryOp, operand: &MirExpr) -> Option<MirExprKind> {
    match (op, &operand.kind, &operand.ty) {
        (UnaryOp::Not, MirExprKind::Bool(b), _) => Some(MirExprKind::Bool(!b)),
        (UnaryOp::Not, MirExprKind::Int(n), _) => Some(MirExprKind::Bool(*n == 0)),
        (UnaryOp::Neg, MirExprKind::Int(n), MirType::Int(w)) if w.is_signed() && w.in_range(*n) => {
            w.checked_sub(0, *n).ok().map(MirExprKind::Int)
        }
        (UnaryOp::Neg, MirExprKind::Float(f), MirType::Float32 | MirType::Float64) => Some(MirExprKind::Float(-f)),
        _ => None,
    }
}

fn compare<T: PartialOrd>(op: BinOp, a: &T, b: &T) -> Option<bool> {
    Some(match op {
        BinOp::Eq => a == b,
        BinOp::Ne => a != b,
        BinOp::Lt => a < b,
        BinOp::Le => a <= b,
        BinOp::Gt => a > b,
        BinOp::Ge => a >= b,
        _ => return None,
    })
}

fn fold_binary(op: BinOp, l: &MirExpr, r: &MirExpr) -> Option<MirExprKind> {
    match (&l.kind, &r.kind, &l.ty) {
        (MirExprKind::Int(a), MirExprKind::Int(b), MirType::Int(w)) => {
            let (a, b) = (*a, *b);
            if !w.in_range(a) || !w.in_range(b) {
                return None;
            }
            let value = match op {
                BinOp::Add => w.checked_add(a, b),
                BinOp::Sub => w.checked_sub(a, b),
                BinOp::Mul => w.checked_mul(a, b),
                BinOp::Div | BinOp::Rem if b == 0 || (w.is_signed() && a == w.min_val() && b == -1) => return None,
                BinOp::Div => w.checked_div(a, b),
                BinOp::Rem => w.checked_rem(a, b),
                _ => return compare(op, &a, &b).map(MirExprKind::Bool),
            };
            value.ok().filter(|v| w.in_range(*v)).map(MirExprKind::Int)
        }
        (MirExprKind::Float(a), MirExprKind::Float(b), ty @ (MirType::Float32 | MirType::Float64)) => {
            let (a, b) = (*a, *b);
            let value = match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                _ => return compare(op, &a, &b).map(MirExprKind::Bool),
            };
            Some(MirExprKind::Float(if *ty == MirType::Float32 { round_f32(value) } else { value }))
        }
        (MirExprKind::Bool(a), MirExprKind::Bool(b), _) => match op {
            BinOp::And => Some(MirExprKind::Bool(*a && *b)),
            BinOp::Or => Some(MirExprKind::Bool(*a || *b)),
            BinOp::Eq | BinOp::Ne => compare(op, a, b).map(MirExprKind::Bool),
            _ => None,
        },
        _ => None,
    }
}

fn fold_cast(inner: &MirExpr, dst: &MirType) -> Option<MirExprKind> {
    match (&inner.kind, &inner.ty, dst) {
        (MirExprKind::Int(n), MirType::Int(sw), MirType::Int(dw)) if sw.in_range(*n) && dw.in_range(*n) => {
            Some(MirExprKind::Int(*n))
        }
        (MirExprKind::Int(n), MirType::Int(sw), MirType::Bool) if sw.in_range(*n) => Some(MirExprKind::Bool(*n != 0)),
        (MirExprKind::Bool(b), MirType::Bool, MirType::Int(_)) => Some(MirExprKind::Int(i128::from(*b))),
        (MirExprKind::Float(f), MirType::Float32, MirType::Float64) => Some(MirExprKind::Float(*f)),
        (MirExprKind::Float(f), MirType::Float64, MirType::Float32) => Some(MirExprKind::Float(round_f32(*f))),
        _ => None,
    }
}

/// Calls and aggregate types referenced by reachable `SAL-MIR` code.
#[derive(Debug, Default)]
pub(super) struct TypeRefs {
    pub calls: BTreeSet<String>,
    types: BTreeSet<String>,
}

fn aggregate_name(ty: &MirType) -> Option<&str> {
    match ty {
        MirType::Record(n) | MirType::Choice(n) => Some(n),
        MirType::Array(elem, _) => aggregate_name(elem),
        _ => None,
    }
}

impl TypeRefs {
    fn ty(&mut self, ty: &MirType) {
        if let Some(n) = aggregate_name(ty) {
            self.types.insert(n.to_string());
        }
    }

    // @sace-calls stmts
    pub fn visit_function(&mut self, f: &MirFunction) {
        f.params.iter().for_each(|p| self.ty(&p.ty));
        self.ty(&f.ret);
        self.stmts(&f.body);
    }

    pub fn visit_extern(&mut self, f: &MirExtern) {
        f.params.iter().for_each(|p| self.ty(&p.ty));
        self.ty(&f.ret);
    }

    // @sace-calls expr
    fn stmts(&mut self, stmts: &[MirStmt]) {
        for stmt in stmts {
            match stmt {
                MirStmt::Let { ty, value, .. } => {
                    self.ty(ty);
                    self.expr(value);
                }
                MirStmt::Assign { place, value } => {
                    self.ty(&place.ty);
                    self.expr(value);
                }
                MirStmt::If { cond, then_body, else_body } => {
                    self.expr(cond);
                    self.stmts(then_body);
                    self.stmts(else_body);
                }
                MirStmt::While { cond, body } => {
                    self.expr(cond);
                    self.stmts(body);
                }
                MirStmt::Match { scrutinee, arms } => {
                    self.expr(scrutinee);
                    for arm in arms {
                        if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                            bindings.iter().for_each(|b| self.ty(&b.ty));
                        }
                        self.stmts(&arm.body);
                    }
                }
                MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => self.expr(e),
                MirStmt::Return(None) => {}
            }
        }
    }

    fn expr(&mut self, e: &MirExpr) {
        self.ty(&e.ty);
        match &e.kind {
            MirExprKind::Field { base: inner, .. }
            | MirExprKind::Unary { operand: inner, .. }
            | MirExprKind::Cast(inner) => self.expr(inner),
            MirExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            MirExprKind::Call { callee, args } => {
                self.calls.insert(callee.clone());
                for arg in args {
                    match arg {
                        MirArg::Value(v) => self.expr(v),
                        MirArg::Place(p) => self.ty(&p.ty),
                    }
                }
            }
            MirExprKind::Runtime { args, .. } => args.iter().for_each(|a| self.expr(a)),
            MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
                fields.iter().for_each(|(_, v)| self.expr(v));
            }
            _ => {}
        }
    }

    /// Referenced aggregate names closed transitively over record / variant field types.
    pub fn aggregate_closure(&self, m: &MirModule) -> BTreeSet<String> {
        let mut keep = BTreeSet::new();
        let mut work: Vec<&str> = self.types.iter().map(String::as_str).collect();
        while let Some(name) = work.pop() {
            if !keep.insert(name.to_string()) {
                continue;
            }
            let record_fields = m.records.get(name).into_iter().flat_map(|r| &r.fields);
            let variant_fields = m.choices.get(name).into_iter().flat_map(|c| &c.variants).flat_map(|v| &v.fields);
            work.extend(record_fields.chain(variant_fields).filter_map(|f| aggregate_name(&f.ty)));
        }
        keep
    }
}

// @sace-calls fold_constants
// @sace-calls verify_mir
/// Run all `SAL-MIR` optimization passes on `module` and verify the resulting IR.
///
/// # Errors
/// Returns [`MirError::Verify`] if post-optimization verification fails.
pub fn optimize_mir(module: &mut MirModule) -> Result<(), MirError> {
    for func in &mut module.functions {
        fold_constants(&mut func.body);
    }
    verify_mir(module)
}

// @sace-calls expr_uses_decimal
pub(super) fn block_uses_decimal(stmts: &[MirStmt], m: &MirModule) -> bool {
    stmts.iter().any(|s| match s {
        MirStmt::Let { ty, value, .. } => m.contains_decimal(ty) || expr_uses_decimal(value, m),
        MirStmt::Assign { value, .. } | MirStmt::Expr(value) => expr_uses_decimal(value, m),
        MirStmt::TrapIf { cond, .. } => expr_uses_decimal(cond, m),
        MirStmt::If { cond, then_body, else_body } => {
            expr_uses_decimal(cond, m) || block_uses_decimal(then_body, m) || block_uses_decimal(else_body, m)
        }
        MirStmt::While { cond, body } => expr_uses_decimal(cond, m) || block_uses_decimal(body, m),
        MirStmt::Match { scrutinee, arms } => {
            expr_uses_decimal(scrutinee, m) || arms.iter().any(|a| block_uses_decimal(&a.body, m))
        }
        MirStmt::Return(v) => v.as_ref().is_some_and(|e| expr_uses_decimal(e, m)),
    })
}

fn expr_uses_decimal(e: &MirExpr, m: &MirModule) -> bool {
    if m.contains_decimal(&e.ty) {
        return true;
    }
    match &e.kind {
        MirExprKind::Unary { operand, .. }
        | MirExprKind::Cast(operand)
        | MirExprKind::Field { base: operand, .. } => expr_uses_decimal(operand, m),
        MirExprKind::Binary { lhs, rhs, .. } => expr_uses_decimal(lhs, m) || expr_uses_decimal(rhs, m),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
            fields.iter().any(|(_, v)| expr_uses_decimal(v, m))
        }
        MirExprKind::Call { args, .. } => args.iter().any(|a| match a {
            super::MirArg::Value(v) => expr_uses_decimal(v, m),
            super::MirArg::Place(_) => false,
        }),
        MirExprKind::Runtime { symbol, args, .. } => {
            symbol.starts_with("sal_rt_dec_") || args.iter().any(|v| expr_uses_decimal(v, m))
        }
        _ => false,
    }
}
