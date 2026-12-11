//! Runtime enforcement of `requires`, `ensures`, and `old(...)` contracts for Cranelift JIT/AOT.

use super::checked::TrapSink;
use super::lower::{FnLowerer, LocalSlot, SlotAddr};
use super::{ClifScalar, JitError, JitType, clif_type_of};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, TrapCode, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{ContractClause, Expr};

/// Deterministic Cranelift user trap code emitted in AOT mode when a contract clause fails.
const CONTRACT_TRAP_CODE: TrapCode = match TrapCode::user(4) {
    Some(code) => code,
    None => TrapCode::INTEGER_OVERFLOW,
};

/// Stable identity key for an [`Expr::Old`] AST node within `&FnDecl.contracts`.
#[must_use]
pub(crate) fn old_expr_key(expr: &Expr) -> usize {
    std::ptr::from_ref(expr).addr()
}

/// Collects every top-level `Expr::Old` node inside `ContractClause::Ensures` clauses
/// in deterministic declaration and left-to-right pre-order.
#[must_use]
pub(crate) fn collect_old_exprs(contracts: &[ContractClause]) -> Vec<(usize, &Expr)> {
    let mut out = Vec::new();
    let mut stack: Vec<&Expr> = Vec::new();
    for clause in contracts {
        if let ContractClause::Ensures(root, _) = clause {
            stack.push(root);
            while let Some(expr) = stack.pop() {
                match expr {
                    Expr::Old { expr: inner, .. } => {
                        out.push((old_expr_key(expr), inner.as_ref()));
                    }
                    Expr::UnitWrap { expr: inner, .. }
                    | Expr::Cast { expr: inner, .. }
                    | Expr::Unary { expr: inner, .. }
                    | Expr::FieldAccess { base: inner, .. }
                    | Expr::Try { expr: inner, .. } => stack.push(inner),
                    Expr::Binary { lhs, rhs, .. } => {
                        stack.push(rhs);
                        stack.push(lhs);
                    }
                    Expr::Call { args, .. } => {
                        for arg in args.iter().rev() {
                            stack.push(&arg.expr);
                        }
                    }
                    Expr::MethodCall { receiver, args, .. } => {
                        for arg in args.iter().rev() {
                            stack.push(&arg.expr);
                        }
                        stack.push(receiver);
                    }
                    Expr::IntLit(..)
                    | Expr::FloatLit(..)
                    | Expr::BoolLit(..)
                    | Expr::StrLit(..)
                    | Expr::Var(..) => {}
                }
            }
        }
    }
    out
}

impl<'a, 'b, 'c, M: ClifModule> FnLowerer<'a, 'b, 'c, M> {
    fn emit_contract_assert(&mut self, expr: &Expr) -> Result<(), JitError> {
        let (cond_val, _) = self.lower_scalar_expr_hint(expr, Some(ClifScalar::Bool))?;
        if self.builder.func.dfg.value_type(cond_val) != types::I64 {
            return self.err("contract clause must evaluate to Bool");
        }
        let is_false = self.builder.ins().icmp_imm_s(IntCC::Equal, cond_val, 0);
        let fn_name = self.fn_name;
        let ret_clif_ty = self.ret_clif_ty();
        let mut trap = TrapSink {
            mode: self.env.mode,
            fn_name,
            ret_clif_ty,
            module: self.jit_module,
            builtins: self.builtins,
        };
        trap.emit_trap_if(self.builder, is_false, CONTRACT_TRAP_CODE)
            .map_err(|message| JitError::Lower {
                function: fn_name.to_string(),
                message,
            })
    }

    /// Evaluates every `requires` clause in declaration order at function entry.
    pub fn emit_requires(&mut self) -> Result<(), JitError> {
        for clause in self.contracts {
            if let ContractClause::Requires(expr, _) = clause {
                self.emit_contract_assert(expr)?;
            }
        }
        Ok(())
    }

    /// Captures all `old(...)` snapshots referenced by `ensures` clauses at function entry
    /// (after all `requires` checks have succeeded).
    pub fn capture_old_snapshots(&mut self) -> Result<(), JitError> {
        let old_exprs = collect_old_exprs(self.contracts);
        if old_exprs.is_empty() {
            return Ok(());
        }
        self.in_old_capture = true;
        let res = (|| -> Result<(), JitError> {
            for (key, inner) in old_exprs {
                let slot = match self.expr_aggregate_kind(inner) {
                    Some(JitType::Record(rec_name)) => {
                        let size = self.env.records.get(&rec_name).map_or(8, |l| l.size_bytes);
                        let (stack_slot, dst) = self.alloc_record_slot(size);
                        self.lower_record_into(inner, &rec_name, dst)?;
                        LocalSlot::Record {
                            rec_name,
                            addr: SlotAddr::Stack(stack_slot),
                        }
                    }
                    Some(JitType::Choice(choice_name)) => {
                        let size = self.env.choices.get(&choice_name).map_or(8, |l| l.size_bytes);
                        let (stack_slot, dst) = self.alloc_record_slot(size);
                        self.lower_choice_into(inner, &choice_name, dst)?;
                        LocalSlot::Choice {
                            choice_name,
                            addr: SlotAddr::Stack(stack_slot),
                        }
                    }
                    _ => {
                        let (val, scalar) = self.lower_scalar_expr(inner)?;
                        let var = self.builder.declare_var(clif_type_of(scalar));
                        self.builder.def_var(var, val);
                        LocalSlot::Scalar { var, ty: scalar }
                    }
                };
                self.old_slots.insert(key, slot);
            }
            Ok(())
        })();
        self.in_old_capture = false;
        res
    }

    /// Evaluates every `ensures` clause in declaration order at function exit, binding
    /// `result` to the return value (or `sret` aggregate) and evaluating `old(...)` via
    /// entry snapshots.
    pub fn emit_ensures(&mut self, ret_val: Value) -> Result<(), JitError> {
        let has_ensures = self
            .contracts
            .iter()
            .any(|c| matches!(c, ContractClause::Ensures(..)));
        if !has_ensures {
            return Ok(());
        }

        let result_slot = if let Some(sret) = self.sret_ptr {
            let ptr_var = self.builder.declare_var(self.env.ptr_ty);
            self.builder.def_var(ptr_var, sret);
            match &self.ret_ty {
                JitType::Record(rec_name) => LocalSlot::Record {
                    rec_name: rec_name.clone(),
                    addr: SlotAddr::Ptr(ptr_var),
                },
                JitType::Choice(choice_name) => LocalSlot::Choice {
                    choice_name: choice_name.clone(),
                    addr: SlotAddr::Ptr(ptr_var),
                },
                JitType::Scalar(ty) => LocalSlot::Scalar {
                    var: ptr_var,
                    ty: *ty,
                },
            }
        } else {
            let scalar = match self.ret_ty {
                JitType::Scalar(s) => s,
                _ => ClifScalar::Handle,
            };
            let res_var = self.builder.declare_var(clif_type_of(scalar));
            self.builder.def_var(res_var, ret_val);
            LocalSlot::Scalar {
                var: res_var,
                ty: scalar,
            }
        };

        let mut contract_locals = self.param_locals.clone();
        contract_locals.insert("result".to_string(), result_slot);
        let saved_locals = std::mem::replace(&mut self.locals, contract_locals);
        let res = (|| -> Result<(), JitError> {
            for clause in self.contracts {
                if let ContractClause::Ensures(expr, _) = clause {
                    self.emit_contract_assert(expr)?;
                }
            }
            Ok(())
        })();
        self.locals = saved_locals;
        res
    }
}
