//! Structured control flow in LLVM IR: `If`, `While`, and `ForRange`, with `Break` /
//! `Continue` resolved through a stack of `(break target, continue target)` labels.
//!
//! `ForRange` evaluates `start` and `end` once, keeps the induction variable in an entry
//! `alloca`, and always routes `continue` through a dedicated step (latch) block that executes
//! `i = add iN i, 1` before re-testing `i < end`, so a `continue` can never spin forever. The
//! test `i < end` guarantees `i <= MAX - 1`, so the step is `add nsw` / `add nuw` (never wraps).
//! `While` continues straight to its condition block.

use super::func::FnEmitter;
use super::{LlvmError, llvm_ty};
use sal_mir::mir::{MirExpr, MirStmt, MirType};

impl FnEmitter<'_> {
    /// Two-armed `If`; the merge block is only opened when some arm falls through.
    pub(super) fn emit_if(&mut self, cond: &MirExpr, then_body: &[MirStmt], else_body: &[MirStmt]) -> Result<(), LlvmError> {
        let c = self.cond_i1(cond)?;
        let (then_l, else_l, merge) = (self.label("then"), self.label("else"), self.label("endif"));
        self.emit(&format!("br i1 {c}, label %{then_l}, label %{else_l}"));
        let then_term = self.branch(&then_l, then_body, &merge)?;
        let else_term = self.branch(&else_l, else_body, &merge)?;
        if then_term && else_term {
            self.terminated = true;
        } else {
            self.start_block(&merge);
        }
        Ok(())
    }

    /// Emit a loop body with `(exit, cont)` on the loop stack, falling through to `next`.
    fn loop_body(&mut self, label: &str, body: &[MirStmt], next: &str, exit: &str, cont: &str) -> Result<(), LlvmError> {
        self.loop_stack.push((exit.to_string(), cont.to_string()));
        let res = self.branch(label, body, next);
        self.loop_stack.pop();
        res.map(drop)
    }

    // @sace-calls loop_body
    /// `while cond`: `continue` re-tests the condition.
    pub(super) fn emit_while(&mut self, cond: &MirExpr, body: &[MirStmt]) -> Result<(), LlvmError> {
        let (head, body_l, exit) = (self.label("while"), self.label("body"), self.label("endwhile"));
        self.emit(&format!("br label %{head}"));
        self.start_block(&head);
        let c = self.cond_i1(cond)?;
        self.emit(&format!("br i1 {c}, label %{body_l}, label %{exit}"));
        self.loop_body(&body_l, body, &head, &exit, &head)?;
        self.start_block(&exit);
        Ok(())
    }

    // @sace-calls loop_body
    /// `for var in start..end` with a dedicated step block (the `continue` target).
    pub(super) fn emit_for_range(&mut self, var: &str, ty: &MirType, start: &MirExpr, end: &MirExpr, body: &[MirStmt]) -> Result<(), LlvmError> {
        let MirType::Int(w) = ty else {
            return self.err(format!("`for` range over non-integer {ty:?}"));
        };
        let lo = self.scalar(start)?;
        let hi = self.scalar(end)?;
        let lt = llvm_ty(ty);
        let slot = self.alloca(ty);
        self.store(ty, &lo, &slot);
        self.locals.insert(var.to_string(), (slot.clone(), ty.clone()));
        let (head, body_l, step, exit) = (self.label("for"), self.label("forbody"), self.label("forstep"), self.label("endfor"));
        self.emit(&format!("br label %{head}"));
        self.start_block(&head);
        let i = self.load(ty, &slot);
        let pred = if w.is_signed() { "slt" } else { "ult" };
        let c = self.assign(&format!("icmp {pred} {lt} {i}, {hi}"));
        self.emit(&format!("br i1 {c}, label %{body_l}, label %{exit}"));
        self.loop_body(&body_l, body, &step, &exit, &step)?;
        self.start_block(&step);
        let cur = self.load(ty, &slot);
        let no_wrap = if w.is_signed() { "nsw" } else { "nuw" };
        let next = self.assign(&format!("add {no_wrap} {lt} {cur}, 1"));
        self.store(ty, &next, &slot);
        self.emit(&format!("br label %{head}"));
        self.start_block(&exit);
        Ok(())
    }

    /// `break` (`is_break`) or `continue` to the innermost loop.
    pub(super) fn emit_loop_exit(&mut self, is_break: bool) -> Result<(), LlvmError> {
        let Some((exit, cont)) = self.loop_stack.last().cloned() else {
            return self.err("`break` / `continue` outside of a loop");
        };
        let target = if is_break { exit } else { cont };
        self.emit(&format!("br label %{target}"));
        self.terminated = true;
        Ok(())
    }
}
