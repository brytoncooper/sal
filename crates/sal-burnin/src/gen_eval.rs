//! Checked reference interpreter for generated `CoreProgram` instances.

use crate::r#gen::{ArithOp, CoreProgram, ExprNode, GuardNode, RelOp, StmtNode};
use std::collections::BTreeMap;

fn eval_expr(prog: &CoreProgram, expr: &ExprNode, env: &BTreeMap<String, i64>) -> Option<i64> {
    match expr {
        ExprNode::Const(n) => Some(*n),
        ExprNode::Var(name) => env.get(name).copied(),
        ExprNode::Neg(inner) => eval_expr(prog, inner, env)?.checked_neg(),
        ExprNode::Bin(op, l, r) => {
            let lv = eval_expr(prog, l, env)?;
            let rv = eval_expr(prog, r, env)?;
            match op {
                ArithOp::Add => lv.checked_add(rv),
                ArithOp::Sub => lv.checked_sub(rv),
                ArithOp::Mul => lv.checked_mul(rv),
                ArithOp::Div if !prog.allow_trap_ops && (rv == 0 || rv == -1) => lv.checked_div(3),
                ArithOp::Div => lv.checked_div(rv),
                ArithOp::Rem if !prog.allow_trap_ops && (rv == 0 || rv == -1) => lv.checked_rem(3),
                ArithOp::Rem => lv.checked_rem(rv),
            }
        }
        ExprNode::FoldHelper(a, b) => {
            let av = eval_expr(prog, a, env)?;
            let bv = eval_expr(prog, b, env)?;
            let prod = av.checked_mul(prog.fold_mul)?;
            let quot = bv.checked_div(prog.fold_div)?;
            prod.checked_add(quot)?.checked_sub(prog.fold_bias)
        }
        ExprNode::UnitBounce(a, b) => {
            let av = eval_expr(prog, a, env)?;
            let bv = eval_expr(prog, b, env)?;
            let sum = av.checked_add(bv)?;
            let diff = av.checked_sub(bv)?.checked_neg()?;
            if sum >= diff {
                sum.checked_add(prog.unit_shift)
            } else {
                diff.checked_sub(prog.unit_shift)
            }
        }
    }
}

fn eval_guard(prog: &CoreProgram, guard: &GuardNode, env: &BTreeMap<String, i64>) -> Option<bool> {
    match guard {
        GuardNode::Rel(op, l, r) => {
            let lv = eval_expr(prog, l, env)?;
            let rv = eval_expr(prog, r, env)?;
            Some(match op {
                RelOp::Eq => lv == rv,
                RelOp::Ne => lv != rv,
                RelOp::Lt => lv < rv,
                RelOp::Le => lv <= rv,
                RelOp::Gt => lv > rv,
                RelOp::Ge => lv >= rv,
            })
        }
        GuardNode::DivGuard { num, den, use_and } => {
            let d1 = eval_expr(prog, den, env)?;
            if *use_and {
                if d1 == 0 {
                    return Some(false);
                }
                let d2 = eval_expr(prog, den, env)?;
                if d2 == -1 {
                    return Some(false);
                }
                let n = eval_expr(prog, num, env)?;
                let d3 = eval_expr(prog, den, env)?;
                Some(n.checked_div(d3)? >= 0)
            } else {
                if d1 == 0 {
                    return Some(true);
                }
                let d2 = eval_expr(prog, den, env)?;
                if d2 == -1 {
                    return Some(true);
                }
                let n = eval_expr(prog, num, env)?;
                let d3 = eval_expr(prog, den, env)?;
                Some(n.checked_div(d3)? > 0)
            }
        }
        GuardNode::And(l, r) => {
            if !eval_guard(prog, l, env)? {
                Some(false)
            } else {
                eval_guard(prog, r, env)
            }
        }
        GuardNode::Or(l, r) => {
            if eval_guard(prog, l, env)? {
                Some(true)
            } else {
                eval_guard(prog, r, env)
            }
        }
        GuardNode::Not(inner) => Some(!eval_guard(prog, inner, env)?),
    }
}

fn eval_stmts(
    prog: &CoreProgram,
    stmts: &[StmtNode],
    env: &mut BTreeMap<String, i64>,
) -> Option<()> {
    for stmt in stmts {
        match stmt {
            StmtNode::Bind { name, rhs, .. } | StmtNode::Set { name, rhs } => {
                let val = eval_expr(prog, rhs, env)?;
                env.insert(name.clone(), val);
            }
            StmtNode::Branch { cond, yes, no } => {
                let chosen = if eval_guard(prog, cond, env)? { yes } else { no };
                let mut inner = env.clone();
                eval_stmts(prog, chosen, &mut inner)?;
                for (k, v) in inner {
                    if env.contains_key(&k) {
                        env.insert(k, v);
                    }
                }
            }
            StmtNode::Loop { idx, bound, body } => {
                let mut i = 0i64;
                while i < *bound {
                    let mut inner = env.clone();
                    inner.insert(idx.clone(), i);
                    eval_stmts(prog, body, &mut inner)?;
                    for (k, v) in inner {
                        if env.contains_key(&k) {
                            env.insert(k, v);
                        }
                    }
                    i = i.checked_add(1)?;
                }
            }
        }
    }
    Some(())
}

/// Evaluate a generated `CoreProgram` with exact checked 64-bit semantics (`None` = trap).
#[must_use]
pub fn eval_core_program(prog: &CoreProgram) -> Option<i64> {
    let mut env = BTreeMap::new();
    eval_stmts(prog, &prog.stmts, &mut env)?;
    eval_expr(prog, &prog.ret, &env)
}
