//! WebAssembly structured control flow for half-open `for` ranges and `break` / `continue`
//! (branch depths derived from [`CodeBuf::depth`](super::encode::CodeBuf::depth)), plus the
//! value sinks that let `if` / `match` branches yield scalars or aggregates in expression
//! position. Diverging branches (`return`, `break`, `continue`) simply never deliver a value.

use super::encode::ValType;
use super::lower::{Binding, MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, emit_zero_val, wasm_val_type};
use super::{AggKind, RetShape, WasmError, WasmType};
use sal_core::ast::{Expr, Pattern, Stmt};
use sal_core::numeric::IntWidth;

/// Where the branches of an `if` / `match` deliver their result.
pub(super) enum WasmSink {
    /// Statement form: branches produce no value.
    Stmt,
    /// Scalar expression: every value branch stores into one lazily created local.
    Scalar { hint: Option<WasmScalar>, slot: Option<(u32, WasmScalar)> },
    /// Aggregate expression: every value branch writes its aggregate into `dst`.
    Agg { kind: AggKind, dst: MemLoc },
}

impl WasmSink {
    pub const fn yields_value(&self) -> bool {
        !matches!(self, Self::Stmt)
    }
}

/// True when every path through `body` leaves it via `return`, `break` or `continue`.
// @sace-calls expr_diverges
fn stmts_diverge(body: &[Stmt]) -> bool {
    body.iter().any(|stmt| match stmt {
        Stmt::Return { .. } | Stmt::Break(_) | Stmt::Continue(_) => true,
        Stmt::If { then_body, else_body, .. } => stmts_diverge(then_body) && stmts_diverge(else_body),
        Stmt::Match { arms, .. } => {
            arms.iter().any(|arm| matches!(arm.pattern, Pattern::Wildcard))
                && arms.iter().all(|arm| stmts_diverge(&arm.body))
        }
        Stmt::Let { value, .. } | Stmt::Assign { value, .. } | Stmt::Expr { expr: value, .. } => expr_diverges(value),
        Stmt::While { .. } | Stmt::ForRange { .. } => false,
    })
}

/// True for an `if` / `match` expression none of whose branches yields a value.
// @sace-calls stmts_diverge
fn expr_diverges(expr: &Expr) -> bool {
    match expr {
        Expr::If { then_body, else_body, .. } => stmts_diverge(then_body) && stmts_diverge(else_body),
        Expr::Match { arms, .. } => !arms.is_empty() && arms.iter().all(|arm| stmts_diverge(&arm.body)),
        _ => false,
    }
}

impl WasmEmitter<'_> {
    /// Lowers one branch body in its own binding scope; in value form the trailing
    /// `Stmt::Expr` is delivered to `sink`.
    // @sace-calls deliver_branch_value
    pub fn emit_arm(&mut self, body: &[Stmt], sink: &mut WasmSink) -> Result<(), WasmError> {
        let (init, tail) = match (sink.yields_value(), body.split_last()) {
            (true, Some((Stmt::Expr { expr, .. }, init))) => (init, Some(expr)),
            _ => (body, None),
        };
        let saved = self.bindings.clone();
        let res = self.emit_block(init).and_then(|()| match tail {
            Some(tail) => self.deliver_branch_value(tail, sink),
            None => Ok(()),
        });
        self.bindings = saved;
        res
    }

    /// True for calls whose result is `Unit` (no WebAssembly value).
    fn yields_unit(&self, expr: &Expr) -> bool {
        let Expr::Call { callee, .. } = expr else {
            return false;
        };
        let ret = self.env.fns.get(callee).map(|d| &d.ret).or_else(|| self.env.extern_fns.get(callee).map(|e| &e.ret));
        ret == Some(&RetShape::Void)
    }

    // @sace-calls yields_unit
    // @sace-calls expr_diverges
    fn deliver_branch_value(&mut self, tail: &Expr, sink: &mut WasmSink) -> Result<(), WasmError> {
        match sink {
            WasmSink::Stmt => self.emit_expr_stmt(tail),
            WasmSink::Agg { kind, dst } => {
                let (kind, dst) = (kind.clone(), dst.clone());
                self.emit_agg_into(tail, &kind, &dst)
            }
            // A diverging tail (`if` / `match` whose branches all exit) delivers no value, so
            // its placeholder type never locks the join slot.
            WasmSink::Scalar { .. } if expr_diverges(tail) => self.emit_expr_stmt(tail),
            WasmSink::Scalar { hint, slot } => {
                let got = if self.yields_unit(tail) {
                    self.emit_expr_stmt(tail)?;
                    self.code.i64_const(0);
                    WasmScalar::Int(IntWidth::Int64)
                } else {
                    self.emit_expr_hint(tail, slot.map(|(_, s)| s).or(*hint))?
                };
                match *slot {
                    Some((idx, scalar)) if wasm_val_type(scalar) == wasm_val_type(got) => self.code.local_set(idx),
                    Some((_, scalar)) => {
                        return self.fail(format!("branch value type mismatch: expected {scalar:?}, got {got:?}"));
                    }
                    None => {
                        let idx = self.fresh_local(wasm_val_type(got));
                        self.code.local_set(idx);
                        *slot = Some((idx, got));
                    }
                }
                Ok(())
            }
        }
    }

    /// Lowers an `if` / `match` expression with the given sink.
    fn emit_branch(&mut self, expr: &Expr, sink: &mut WasmSink) -> Result<(), WasmError> {
        match expr {
            Expr::If { cond, then_body, else_body, .. } => self.emit_if(cond, then_body, else_body, sink),
            Expr::Match { scrutinee, arms, .. } => self.emit_match(scrutinee, arms, sink),
            _ => self.fail("expected an `if` or `match` expression"),
        }
    }

    /// Scalar-valued `if` / `match`: pushes the joined value (zero when every branch diverged).
    // @sace-calls emit_branch
    pub fn emit_branch_value(&mut self, expr: &Expr, hint: Option<WasmScalar>) -> Result<WasmScalar, WasmError> {
        let hint = hint.or_else(|| self.infer_scalar_of(expr));
        let mut sink = WasmSink::Scalar { hint, slot: None };
        self.emit_branch(expr, &mut sink)?;
        if let WasmSink::Scalar { slot: Some((idx, scalar)), .. } = sink {
            self.code.local_get(idx);
            return Ok(scalar);
        }
        let scalar = hint.unwrap_or(WasmScalar::Int(IntWidth::Int64));
        emit_zero_val(&mut self.code, wasm_val_type(scalar));
        Ok(scalar)
    }

    /// Aggregate-valued `if` / `match`: every value branch writes into `dst`.
    // @sace-calls emit_branch
    pub fn emit_branch_into(&mut self, expr: &Expr, kind: &AggKind, dst: &MemLoc) -> Result<(), WasmError> {
        self.emit_branch(expr, &mut WasmSink::Agg { kind: kind.clone(), dst: dst.clone() })
    }

    pub fn infer_scalar_of(&self, expr: &Expr) -> Option<WasmScalar> {
        match self.infer_expr_type(expr) {
            Some(WasmType::Scalar(s)) => Some(s),
            _ => None,
        }
    }

    /// `for var in start..end`: both bounds are evaluated once and must share one integer type
    /// (an untyped bound takes its sibling's); the counter never passes `end`, so the
    /// increment cannot overflow, and unsigned bounds use unsigned compares.
    /// Layout: `block $exit (loop (br_if $exit (i >= hi)) (block $cont body) i += 1 (br 0))`.
    pub fn emit_for_range(&mut self, var: &str, start: &Expr, end: &Expr, body: &[Stmt]) -> Result<(), WasmError> {
        // An untyped literal `start` has no effects, so `end` goes first and fixes the type.
        let end_first = start.is_untyped_numeric() && !end.is_untyped_numeric();
        let (first, second) = if end_first { (end, start) } else { (start, end) };
        let scalar = self.emit_expr(first)?;
        let WasmScalar::Int(width) = scalar else {
            return self.fail(format!("`for` range bounds must be integers, got {scalar:?}"));
        };
        let vty = wasm_val_type(scalar);
        let first_local = self.fresh_local(vty);
        self.code.local_set(first_local);
        let got = self.emit_expr_hint(second, Some(scalar))?;
        if got != scalar {
            return self.fail(format!("`for` range bounds differ in type: {scalar:?} vs {got:?}"));
        }
        let second_local = self.fresh_local(vty);
        self.code.local_set(second_local);
        let (counter, hi) = if end_first { (second_local, first_local) } else { (first_local, second_local) };
        let wide = vty == ValType::I64;
        let lt_op = match (wide, width.is_signed()) {
            (false, true) => 0x48,
            (false, false) => 0x49,
            (true, true) => 0x53,
            (true, false) => 0x54,
        };
        self.code.block_void();
        let exit = self.code.depth();
        self.code.loop_void();
        self.code.local_get(counter);
        self.code.local_get(hi);
        self.code.op(lt_op);
        self.code.op(0x45);
        self.code.br_if(1);
        self.code.block_void();
        let cont = self.code.depth();
        let saved = self.bindings.clone();
        self.bindings.insert(var.to_string(), Binding::Scalar { idx: counter, scalar });
        self.loop_stack.push((exit, cont));
        let res = self.emit_block(body);
        self.loop_stack.pop();
        self.bindings = saved;
        res?;
        self.code.end();
        self.code.local_get(counter);
        if wide {
            self.code.i64_const(1);
            self.code.op(0x7C);
        } else {
            self.code.i32_const(1);
            self.code.op(0x6A);
        }
        self.code.local_set(counter);
        self.code.br(0);
        self.code.end();
        self.code.end();
        Ok(())
    }

    /// `break` / `continue`: branch to the innermost loop's exit / continue block.
    pub fn emit_loop_exit(&mut self, is_break: bool) -> Result<(), WasmError> {
        let Some(&(exit, cont)) = self.loop_stack.last() else {
            return self.fail("`break` / `continue` outside of a loop");
        };
        let target = if is_break { exit } else { cont };
        self.code.br(self.code.depth().saturating_sub(target));
        Ok(())
    }
}
