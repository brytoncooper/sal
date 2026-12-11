//! Structured Cranelift control flow: statement and expression `if`, `while`, half-open `for`
//! ranges, `break` / `continue`, and the value sinks that let `if` / `match` branches yield values.

use super::lower::{FnLowerer, LocalSlot};
use super::numeric::lower_zero_scalar;
use super::{ClifScalar, JitError, JitType, clif_type_of};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, TrapCode, Value};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{Expr, Stmt};

/// Where the branches of an `if` / `match` deliver their result.
pub enum BranchSink {
    /// Statement form: branches produce no value.
    Stmt,
    /// Scalar expression: every value branch jumps to the merge block with one argument.
    Scalar { hint: Option<ClifScalar>, ty: Option<ClifScalar> },
    /// Aggregate expression: every value branch writes its aggregate into `dst`.
    Agg { target: JitType, dst: Value },
}

impl BranchSink {
    pub const fn is_value(&self) -> bool {
        !matches!(self, Self::Stmt)
    }
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// Lowers one branch body. In value form the trailing `Stmt::Expr` is delivered to `sink`
    /// and the branch jumps to `merge` itself, leaving `terminated` set; diverging branches
    /// (`return`, `break`, `continue`) never reach `merge`.
    // Each body is its own `Own` scope: its values are dropped before control leaves it.
    // @sace-calls infer_type
    // @sace-calls lower_agg_into
    // @sace-calls own_agg_sink
    // @sace-calls own_return_mode
    // @sace-calls own_scalar_sink
    // @sace-calls own_scope_pop
    // @sace-calls own_scope_push
    pub fn lower_arm_body(&mut self, body: &[Stmt], merge: Block, sink: &mut BranchSink) -> Result<(), JitError> {
        let (init, tail) = match (sink.is_value(), body.split_last()) {
            (true, Some((Stmt::Expr { expr, .. }, init))) => (init, Some(expr)),
            _ => (body, None),
        };
        self.own_scope_push();
        self.lower_stmts(init)?;
        let Some(tail) = tail else {
            return self.own_scope_pop();
        };
        if self.terminated {
            return self.own_scope_pop();
        }
        match sink {
            BranchSink::Stmt => return self.own_scope_pop(),
            BranchSink::Scalar { hint, ty } => {
                let (val, scalar) = self.lower_scalar_expr_hint(tail, hint.or(*ty))?;
                if self.terminated {
                    // A diverging tail (`if` / `match` whose branches all exit) delivers nothing.
                    self.fill_unreachable_tail();
                    return self.own_scope_pop();
                }
                let mode = self.own_return_mode(tail, false);
                let val = self.own_scalar_sink(tail, mode, val)?;
                let actual = self.builder.func.dfg.value_type(val);
                match ty {
                    Some(prev) if clif_type_of(*prev) != actual => {
                        return self.err(format!("branch value type mismatch: expected {prev:?}, got {actual}"));
                    }
                    Some(_) => {}
                    None => {
                        self.builder.append_block_param(merge, actual);
                        *ty = Some(scalar);
                    }
                }
                self.own_scope_pop()?;
                self.builder.ins().jump(merge, &[BlockArg::Value(val)]);
            }
            BranchSink::Agg { target, dst } => {
                let (target, dst) = (target.clone(), *dst);
                self.lower_agg_into(tail, &target, dst)?;
                if self.terminated {
                    self.fill_unreachable_tail();
                    return self.own_scope_pop();
                }
                if let Some(src) = self.infer_type(tail) {
                    let mode = self.own_return_mode(tail, false);
                    self.own_agg_sink(tail, mode, &src, dst)?;
                }
                self.own_scope_pop()?;
                self.builder.ins().jump(merge, &[]);
            }
        }
        self.terminated = true;
        Ok(())
    }

    /// Joins the branches of an `if` / `match` at `merge`. Value forms always continue in
    /// `merge` and return the joined scalar; when every branch diverged, `merge` has no
    /// predecessors, so `terminated` stays set and the returned placeholder is dead code
    /// whose type never constrains an enclosing branch join.
    pub fn finish_branches(&mut self, merge: Block, all_terminated: bool, sink: &BranchSink) -> Option<Value> {
        if !sink.is_value() && all_terminated {
            self.builder.seal_block(merge);
            self.terminated = true;
            return None;
        }
        self.builder.switch_to_block(merge);
        self.builder.seal_block(merge);
        self.terminated = sink.is_value() && self.builder.is_unreachable();
        match sink {
            BranchSink::Scalar { ty: Some(_), .. } => self.builder.block_params(merge).first().copied(),
            BranchSink::Scalar { ty: None, hint } => {
                Some(lower_zero_scalar(self.builder, hint.unwrap_or(ClifScalar::Handle)))
            }
            BranchSink::Stmt | BranchSink::Agg { .. } => None,
        }
    }

    // @sace-calls lower_arm_body
    fn lower_branch(&mut self, block: Block, body: &[Stmt], merge: Block, sink: &mut BranchSink) -> Result<bool, JitError> {
        self.builder.switch_to_block(block);
        self.builder.seal_block(block);
        self.terminated = false;
        let saved_locals = (self.locals.clone(), self.local_types.clone());
        let res = self.lower_arm_body(body, merge, sink);
        (self.locals, self.local_types) = saved_locals;
        res?;
        if !self.terminated {
            self.builder.ins().jump(merge, &[]);
        }
        Ok(self.terminated)
    }

    // @sace-calls lower_branch
    // @sace-calls finish_branches
    pub fn lower_if(
        &mut self,
        cond: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        sink: &mut BranchSink,
    ) -> Result<Option<Value>, JitError> {
        let (cond_val, _) = self.lower_scalar_expr(cond)?;
        let then_block = self.builder.create_block();
        let else_block = self.builder.create_block();
        let merge_block = self.builder.create_block();
        self.builder.ins().brif(cond_val, then_block, &[], else_block, &[]);
        let then_term = self.lower_branch(then_block, then_body, merge_block, sink)?;
        let else_term = self.lower_branch(else_block, else_body, merge_block, sink)?;
        Ok(self.finish_branches(merge_block, then_term && else_term, sink))
    }

    /// Scalar-valued `if` / `match` expression (including `Unit` and all-diverging `Never`).
    // @sace-calls lower_if
    pub fn lower_branch_value(&mut self, expr: &Expr, hint: Option<ClifScalar>) -> Result<(Value, ClifScalar), JitError> {
        let mut sink = BranchSink::Scalar { hint, ty: None };
        let joined = match expr {
            Expr::If { cond, then_body, else_body, .. } => self.lower_if(cond, then_body, else_body, &mut sink)?,
            Expr::Match { scrutinee, arms, .. } => self.lower_match(scrutinee, arms, &mut sink)?,
            _ => return self.err("expected an `if` or `match` expression"),
        };
        let BranchSink::Scalar { ty, .. } = sink else {
            return self.err("scalar branch sink changed kind");
        };
        let scalar = ty.or(hint).unwrap_or(ClifScalar::Handle);
        match joined {
            Some(val) => Ok((val, scalar)),
            None => self.err("`if` / `match` expression produced no value"),
        }
    }

    /// Aggregate-valued `if` / `match` expression written into `dst`.
    // @sace-calls lower_if
    pub fn lower_branch_into(&mut self, expr: &Expr, target: &JitType, dst: Value) -> Result<(), JitError> {
        let mut sink = BranchSink::Agg { target: target.clone(), dst };
        match expr {
            Expr::If { cond, then_body, else_body, .. } => self.lower_if(cond, then_body, else_body, &mut sink)?,
            Expr::Match { scrutinee, arms, .. } => self.lower_match(scrutinee, arms, &mut sink)?,
            _ => return self.err("expected an `if` or `match` expression"),
        };
        Ok(())
    }

    // @sace-calls lower_branch
    pub fn lower_while(&mut self, cond: &Expr, body: &[Stmt]) -> Result<(), JitError> {
        let header = self.builder.create_block();
        let body_block = self.builder.create_block();
        let exit = self.builder.create_block();
        self.builder.ins().jump(header, &[]);
        self.builder.switch_to_block(header);
        let (cond_val, _) = self.lower_scalar_expr(cond)?;
        self.builder.ins().brif(cond_val, body_block, &[], exit, &[]);
        self.loop_stack.push((exit, header));
        self.own_loop_depths.push(self.own_scopes.len());
        let res = self.lower_branch(body_block, body, header, &mut BranchSink::Stmt);
        self.own_loop_depths.pop();
        self.loop_stack.pop();
        res?;
        self.builder.seal_block(header);
        self.builder.switch_to_block(exit);
        self.builder.seal_block(exit);
        self.terminated = false;
        Ok(())
    }

    /// `for var in start..end`: both bounds are evaluated once, before the loop; `continue`
    /// jumps to the step block so the increment always runs. `i < end` holds inside the body,
    /// so `i + 1` cannot overflow even for `0..255` over `UInt8`.
    // @sace-calls lower_branch
    pub fn lower_for_range(&mut self, var: &str, start: &Expr, end: &Expr, body: &[Stmt]) -> Result<(), JitError> {
        let (lo, hi, scalar) = if start.is_untyped_numeric() && !end.is_untyped_numeric() {
            let (hi, hs) = self.lower_scalar_expr(end)?;
            let (lo, _) = self.lower_scalar_expr_hint(start, Some(hs))?;
            (lo, hi, hs)
        } else {
            let (lo, ls) = self.lower_scalar_expr(start)?;
            let (hi, _) = self.lower_scalar_expr_hint(end, Some(ls))?;
            (lo, hi, ls)
        };
        let ClifScalar::Int(width) = scalar else {
            return self.err("`for` range bounds must be integers");
        };
        let ty = clif_type_of(scalar);
        if self.builder.func.dfg.value_type(lo) != ty || self.builder.func.dfg.value_type(hi) != ty {
            return self.err("`for` range bounds must share one integer type");
        }
        let index = self.builder.declare_var(ty);
        self.builder.def_var(index, lo);
        let (header, body_block, step, exit) =
            (self.builder.create_block(), self.builder.create_block(), self.builder.create_block(), self.builder.create_block());
        self.builder.ins().jump(header, &[]);
        self.builder.switch_to_block(header);
        let cur = self.builder.use_var(index);
        let cc = if width.is_signed() { IntCC::SignedLessThan } else { IntCC::UnsignedLessThan };
        let more = self.builder.ins().icmp(cc, cur, hi);
        self.builder.ins().brif(more, body_block, &[], exit, &[]);
        let saved_locals = (self.locals.clone(), self.local_types.clone());
        self.locals.insert(var.to_string(), LocalSlot::Scalar { var: index, ty: scalar });
        self.local_types.insert(var.to_string(), sal_core::ast::TypeExpr::named(format!("{width:?}")));
        self.loop_stack.push((exit, step));
        self.own_loop_depths.push(self.own_scopes.len());
        let res = self.lower_branch(body_block, body, step, &mut BranchSink::Stmt);
        self.own_loop_depths.pop();
        self.loop_stack.pop();
        (self.locals, self.local_types) = saved_locals;
        res?;
        self.builder.switch_to_block(step);
        self.builder.seal_block(step);
        let cur = self.builder.use_var(index);
        let next = self.builder.ins().iadd_imm_s(cur, 1);
        self.builder.def_var(index, next);
        self.builder.ins().jump(header, &[]);
        self.builder.seal_block(header);
        self.builder.switch_to_block(exit);
        self.builder.seal_block(exit);
        self.terminated = false;
        Ok(())
    }

    /// Closes the current block with an (unreachable) trap when lowering stopped after a
    /// diverging value expression left placeholder instructions in a predecessor-less block.
    pub fn fill_unreachable_tail(&mut self) {
        if !self.terminated {
            return;
        }
        let Some(block) = self.builder.current_block() else {
            return;
        };
        let func = &self.builder.func;
        let filled = func.layout.last_inst(block).is_none_or(|inst| func.dfg.insts[inst].opcode().is_terminator());
        if !filled {
            self.builder.ins().trap(TrapCode::HEAP_OUT_OF_BOUNDS);
        }
    }

    /// `break` jumps to the innermost loop exit; `continue` to its step (or `while` header).
    // @sace-calls own_drop_from
    pub fn lower_loop_exit(&mut self, is_break: bool) -> Result<(), JitError> {
        let Some(&(exit, cont)) = self.loop_stack.last() else {
            return self.err("`break` / `continue` outside of a loop");
        };
        let depth = self.own_loop_depths.last().copied().unwrap_or(0);
        self.own_drop_from(depth)?;
        self.builder.ins().jump(if is_break { exit } else { cont }, &[]);
        self.terminated = true;
        Ok(())
    }
}
