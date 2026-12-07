//! Structured SAL core program AST, generator, and SAL renderer.

use crate::rng::Rng;
use std::fmt::Write as _;

#[derive(Debug, Clone, Copy)]
pub(crate) enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum RelOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone)]
pub(crate) enum ExprNode {
    Const(i64),
    Var(String),
    Neg(Box<ExprNode>),
    Bin(ArithOp, Box<ExprNode>, Box<ExprNode>),
    FoldHelper(Box<ExprNode>, Box<ExprNode>),
    UnitBounce(Box<ExprNode>, Box<ExprNode>),
}

#[derive(Debug, Clone)]
pub(crate) enum GuardNode {
    Rel(RelOp, ExprNode, ExprNode),
    DivGuard {
        num: ExprNode,
        den: ExprNode,
        use_and: bool,
    },
    And(Box<GuardNode>, Box<GuardNode>),
    Or(Box<GuardNode>, Box<GuardNode>),
    Not(Box<GuardNode>),
}

#[derive(Debug, Clone)]
pub(crate) enum StmtNode {
    Bind {
        name: String,
        mutable: bool,
        rhs: ExprNode,
    },
    Set {
        name: String,
        rhs: ExprNode,
    },
    Branch {
        cond: GuardNode,
        yes: Vec<StmtNode>,
        no: Vec<StmtNode>,
    },
    Loop {
        idx: String,
        bound: i64,
        body: Vec<StmtNode>,
    },
}

pub struct CoreProgram {
    pub seed: u64,
    pub(crate) fold_mul: i64,
    pub(crate) fold_div: i64,
    pub(crate) fold_bias: i64,
    pub(crate) unit_shift: i64,
    pub(crate) allow_trap_ops: bool,
    pub(crate) stmts: Vec<StmtNode>,
    pub(crate) ret: ExprNode,
}

fn pick_int(rng: &mut Rng, allow_traps: bool) -> i64 {
    if allow_traps {
        rng.gen_edge_i64()
    } else {
        rng.gen_small_i64()
    }
}

fn build_expr(rng: &mut Rng, vars: &[String], depth: usize, allow_traps: bool) -> ExprNode {
    if depth == 0 {
        if !vars.is_empty() && rng.range(3) != 0 {
            return ExprNode::Var(vars[rng.range(vars.len())].clone());
        }
        return ExprNode::Const(pick_int(rng, allow_traps));
    }
    match rng.range(10) {
        0 => ExprNode::Const(pick_int(rng, allow_traps)),
        1 if !vars.is_empty() => ExprNode::Var(vars[rng.range(vars.len())].clone()),
        2 => ExprNode::Neg(Box::new(build_expr(rng, vars, depth - 1, allow_traps))),
        3 => ExprNode::FoldHelper(
            Box::new(build_expr(rng, vars, depth - 1, allow_traps)),
            Box::new(build_expr(rng, vars, depth - 1, allow_traps)),
        ),
        4 => ExprNode::UnitBounce(
            Box::new(build_expr(rng, vars, depth - 1, allow_traps)),
            Box::new(build_expr(rng, vars, depth - 1, allow_traps)),
        ),
        _ => {
            const OPS: [ArithOp; 5] = [
                ArithOp::Add,
                ArithOp::Sub,
                ArithOp::Mul,
                ArithOp::Div,
                ArithOp::Rem,
            ];
            let op = OPS[rng.range(OPS.len())];
            let lhs = build_expr(rng, vars, depth - 1, allow_traps);
            let mut rhs = build_expr(rng, vars, depth - 1, allow_traps);
            if matches!(op, ArithOp::Div | ArithOp::Rem) {
                rhs = crate::gen_wave1::prevent_const_zero_div(rhs, vars);
            }
            ExprNode::Bin(op, Box::new(lhs), Box::new(rhs))
        }
    }
}

fn build_guard(rng: &mut Rng, vars: &[String], depth: usize, allow_traps: bool) -> GuardNode {
    if depth == 0 {
        if rng.range(5) == 0 {
            let den = crate::gen_wave1::prevent_const_zero_div(
                build_expr(rng, vars, 1, allow_traps),
                vars,
            );
            return GuardNode::DivGuard {
                num: build_expr(rng, vars, 1, allow_traps),
                den,
                use_and: rng.next_bool(),
            };
        }
        const RELS: [RelOp; 6] = [
            RelOp::Eq,
            RelOp::Ne,
            RelOp::Lt,
            RelOp::Le,
            RelOp::Gt,
            RelOp::Ge,
        ];
        return GuardNode::Rel(
            RELS[rng.range(RELS.len())],
            build_expr(rng, vars, 1, allow_traps),
            build_expr(rng, vars, 1, allow_traps),
        );
    }
    match rng.range(4) {
        0 => GuardNode::Not(Box::new(build_guard(rng, vars, depth - 1, allow_traps))),
        1 => GuardNode::And(
            Box::new(build_guard(rng, vars, depth - 1, allow_traps)),
            Box::new(build_guard(rng, vars, depth - 1, allow_traps)),
        ),
        2 => GuardNode::Or(
            Box::new(build_guard(rng, vars, depth - 1, allow_traps)),
            Box::new(build_guard(rng, vars, depth - 1, allow_traps)),
        ),
        _ => build_guard(rng, vars, 0, allow_traps),
    }
}

#[derive(Clone, Copy)]
struct BlockCfg {
    allow_loop: bool,
    branch_depth: usize,
    allow_traps: bool,
}

fn build_block(
    rng: &mut Rng,
    all_vars: &[String],
    mut_vars: &[String],
    seq: &mut usize,
    bcfg: BlockCfg,
    count: usize,
) -> Vec<StmtNode> {
    let mut vars = all_vars.to_vec();
    let mut muts = mut_vars.to_vec();
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let span = if bcfg.allow_loop { 5 } else if bcfg.branch_depth > 0 { 4 } else { 2 };
        match rng.range(span) {
            0 => {
                let name = format!("v{}", *seq);
                *seq += 1;
                let mutable = rng.next_bool();
                let rhs = build_expr(rng, &vars, 2, bcfg.allow_traps);
                out.push(StmtNode::Bind { name: name.clone(), mutable, rhs });
                vars.push(name.clone());
                if mutable {
                    muts.push(name);
                }
            }
            1 if !muts.is_empty() => {
                let name = muts[rng.range(muts.len())].clone();
                let rhs = build_expr(rng, &vars, 2, bcfg.allow_traps);
                out.push(StmtNode::Set { name, rhs });
            }
            2 | 3 if bcfg.branch_depth > 0 => {
                let cond = build_guard(rng, &vars, 1, bcfg.allow_traps);
                let sub = BlockCfg {
                    allow_loop: false,
                    branch_depth: bcfg.branch_depth - 1,
                    allow_traps: bcfg.allow_traps,
                };
                let yes_len = 1 + rng.range(2);
                let yes = build_block(rng, &vars, &muts, seq, sub, yes_len);
                let no_len = 1 + rng.range(2);
                let no = build_block(rng, &vars, &muts, seq, sub, no_len);
                out.push(StmtNode::Branch { cond, yes, no });
            }
            4 if bcfg.allow_loop && !muts.is_empty() => {
                let idx = format!("k{}", *seq);
                *seq += 1;
                let bound = rng.range_i64(1, 5);
                let mut inner_vars = vars.clone();
                inner_vars.push(idx.clone());
                let sub = BlockCfg {
                    allow_loop: false,
                    branch_depth: 1,
                    allow_traps: bcfg.allow_traps,
                };
                let body = build_block(rng, &inner_vars, &muts, seq, sub, 2);
                out.push(StmtNode::Loop { idx, bound, body });
            }
            _ => {
                let name = format!("t{}", *seq);
                *seq += 1;
                let rhs = build_expr(rng, &vars, 1, bcfg.allow_traps);
                out.push(StmtNode::Bind { name: name.clone(), mutable: false, rhs });
                vars.push(name);
            }
        }
    }
    out
}

pub fn generate_core_program(rng: &mut Rng, seed: u64, allow_trap_ops: bool) -> CoreProgram {
    const DIVISORS: [i64; 6] = [2, -3, 5, -7, 11, -13];
    let fold_mul = rng.range_i64(-7, 7);
    let fold_div = DIVISORS[rng.range(DIVISORS.len())];
    let fold_bias = pick_int(rng, allow_trap_ops);
    let unit_shift = rng.range_i64(-40, 40);
    let mut seq = 0usize;
    let init_vars = vec!["s0".to_string(), "s1".to_string()];
    let mut stmts = vec![
        StmtNode::Bind { name: "s0".to_string(), mutable: true, rhs: ExprNode::Const(pick_int(rng, allow_trap_ops)) },
        StmtNode::Bind { name: "s1".to_string(), mutable: true, rhs: ExprNode::Const(pick_int(rng, allow_trap_ops)) },
    ];
    let count = 3 + rng.range(4);
    let root_cfg = BlockCfg { allow_loop: true, branch_depth: 2, allow_traps: allow_trap_ops };
    stmts.extend(build_block(rng, &init_vars, &init_vars, &mut seq, root_cfg, count));
    let ret = build_expr(rng, &init_vars, 2, allow_trap_ops);
    CoreProgram { seed, fold_mul, fold_div, fold_bias, unit_shift, allow_trap_ops, stmts, ret }
}

fn write_expr(expr: &ExprNode, allow_traps: bool, out: &mut String) {
    match expr {
        ExprNode::Const(n) if *n < 0 => { let _ = write!(out, "({n})"); }
        ExprNode::Const(n) => { let _ = write!(out, "{n}"); }
        ExprNode::Var(v) => out.push_str(v),
        ExprNode::Neg(inner) => { out.push_str("(-"); write_expr(inner, allow_traps, out); out.push(')'); }
        ExprNode::Bin(ArithOp::Div, l, r) if !allow_traps => {
            out.push_str("guardedDiv("); write_expr(l, allow_traps, out); out.push_str(", "); write_expr(r, allow_traps, out); out.push(')');
        }
        ExprNode::Bin(ArithOp::Rem, l, r) if !allow_traps => {
            out.push_str("guardedRem("); write_expr(l, allow_traps, out); out.push_str(", "); write_expr(r, allow_traps, out); out.push(')');
        }
        ExprNode::Bin(op, l, r) => {
            let sym = match op { ArithOp::Add => "+", ArithOp::Sub => "-", ArithOp::Mul => "*", ArithOp::Div => "/", ArithOp::Rem => "%" };
            out.push('('); write_expr(l, allow_traps, out); let _ = write!(out, " {sym} "); write_expr(r, allow_traps, out); out.push(')');
        }
        ExprNode::FoldHelper(a, b) => {
            out.push_str("foldPair("); write_expr(a, allow_traps, out); out.push_str(", "); write_expr(b, allow_traps, out); out.push(')');
        }
        ExprNode::UnitBounce(a, b) => {
            out.push_str("(ticksBlend("); write_expr(a, allow_traps, out); out.push_str(" Ticks, "); write_expr(b, allow_traps, out); out.push_str(" Ticks) as Int)");
        }
    }
}

fn write_guard(g: &GuardNode, allow_traps: bool, out: &mut String) {
    match g {
        GuardNode::Rel(op, l, r) => {
            let sym = match op { RelOp::Eq => "==", RelOp::Ne => "!=", RelOp::Lt => "<", RelOp::Le => "<=", RelOp::Gt => ">", RelOp::Ge => ">=" };
            out.push('('); write_expr(l, allow_traps, out); let _ = write!(out, " {sym} "); write_expr(r, allow_traps, out); out.push(')');
        }
        GuardNode::DivGuard { num, den, use_and } => {
            let (cmp, op, rhs_cmp) = if *use_and { ("!=", "and", ">= 0") } else { ("==", "or", "> 0") };
            out.push('('); write_expr(den, allow_traps, out); let _ = write!(out, " {cmp} 0 {op} ");
            write_expr(den, allow_traps, out); let _ = write!(out, " {cmp} -1 {op} (");
            write_expr(num, allow_traps, out); out.push_str(" / "); write_expr(den, allow_traps, out);
            let _ = write!(out, ") {rhs_cmp})");
        }
        GuardNode::And(l, r) => { out.push('('); write_guard(l, allow_traps, out); out.push_str(" and "); write_guard(r, allow_traps, out); out.push(')'); }
        GuardNode::Or(l, r) => { out.push('('); write_guard(l, allow_traps, out); out.push_str(" or "); write_guard(r, allow_traps, out); out.push(')'); }
        GuardNode::Not(inner) => { out.push_str("(not "); write_guard(inner, allow_traps, out); out.push(')'); }
    }
}

fn write_stmts(stmts: &[StmtNode], indent: usize, allow_traps: bool, out: &mut String) {
    let pad = " ".repeat(indent);
    for s in stmts {
        match s {
            StmtNode::Bind { name, mutable, rhs } => {
                let kw = if *mutable { "let mut" } else { "let" };
                let _ = write!(out, "{pad}{kw} {name} = "); write_expr(rhs, allow_traps, out); out.push('\n');
            }
            StmtNode::Set { name, rhs } => {
                let _ = write!(out, "{pad}{name} = "); write_expr(rhs, allow_traps, out); out.push('\n');
            }
            StmtNode::Branch { cond, yes, no } => {
                let _ = write!(out, "{pad}if "); write_guard(cond, allow_traps, out); out.push('\n');
                write_stmts(yes, indent + 2, allow_traps, out);
                let _ = writeln!(out, "{pad}else");
                write_stmts(no, indent + 2, allow_traps, out);
                let _ = writeln!(out, "{pad}end");
            }
            StmtNode::Loop { idx, bound, body } => {
                let _ = writeln!(out, "{pad}let mut {idx} = 0\n{pad}while {idx} < {bound}");
                write_stmts(body, indent + 2, allow_traps, out);
                let _ = writeln!(out, "{pad}  {idx} = {idx} + 1\n{pad}end");
            }
        }
    }
}

pub fn render_core_sal(prog: &CoreProgram) -> String {
    let mut out = format!(
        "unit Ticks: Int\n\n\
         function guardedDiv(a: Int, b: Int) returns Int\n  effects none\ndo\n  if b == 0 or b == -1\n    return a / 3\n  else\n    return a / b\n  end\nend\n\n\
         function guardedRem(a: Int, b: Int) returns Int\n  effects none\ndo\n  if b == 0 or b == -1\n    return a % 3\n  else\n    return a % b\n  end\nend\n\n\
         function foldPair(a: Int, b: Int) returns Int\n  effects none\ndo\n  let p = (a * ({})) + (b / ({}))\n  return p - ({})\nend\n\n\
         function ticksBlend(a: Ticks, b: Ticks) returns Ticks\n  effects none\ndo\n  let sum = a + b\n  let diff = -(a - b)\n  if sum >= diff\n    return sum + ({}) Ticks\n  else\n    return diff - ({}) Ticks\n  end\nend\n\n\
         function entry() returns Int\n  effects none\ndo\n",
        prog.fold_mul, prog.fold_div, prog.fold_bias, prog.unit_shift, prog.unit_shift
    );
    write_stmts(&prog.stmts, 2, prog.allow_trap_ops, &mut out);
    out.push_str("  return ");
    write_expr(&prog.ret, prog.allow_trap_ops, &mut out);
    out.push_str("\nend\n");
    out
}
