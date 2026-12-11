//! Runtime enforcement of `requires`, `ensures`, and `old(...)` contracts for Cranelift JIT/AOT.

use super::checked::TrapSink;
use super::lower::{FnLowerer, LocalSlot, SlotAddr};
use super::{ClifScalar, JitError, JitType, clif_type_of};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, TrapCode, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{ContractClause, Expr, ParamMode, Stmt};
use std::collections::BTreeMap;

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

/// One pending node of the `old(...)` collection walk.
enum OldWalk<'e> {
    Expr(&'e Expr),
    Stmt(&'e Stmt),
}

/// Pushes the children of `stmt` so they pop in left-to-right source order.
fn push_stmt_children<'e>(stmt: &'e Stmt, stack: &mut Vec<OldWalk<'e>>) {
    let mut children: Vec<OldWalk<'e>> = Vec::new();
    match stmt {
        Stmt::Let { value, .. } => children.push(OldWalk::Expr(value)),
        Stmt::Assign { target, value, .. } => children.extend([OldWalk::Expr(target), OldWalk::Expr(value)]),
        Stmt::If { cond, then_body, else_body, .. } => {
            children.push(OldWalk::Expr(cond));
            children.extend(then_body.iter().chain(else_body).map(OldWalk::Stmt));
        }
        Stmt::While { cond, body, .. } => {
            children.push(OldWalk::Expr(cond));
            children.extend(body.iter().map(OldWalk::Stmt));
        }
        Stmt::ForRange { start, end, body, .. } => {
            children.extend([OldWalk::Expr(start), OldWalk::Expr(end)]);
            children.extend(body.iter().map(OldWalk::Stmt));
        }
        Stmt::Match { scrutinee, arms, .. } => {
            children.push(OldWalk::Expr(scrutinee));
            children.extend(arms.iter().flat_map(|arm| arm.body.iter()).map(OldWalk::Stmt));
        }
        Stmt::Return { value, .. } => children.extend(value.iter().map(OldWalk::Expr)),
        Stmt::Expr { expr, .. } => children.push(OldWalk::Expr(expr)),
        Stmt::Break(_) | Stmt::Continue(_) => {}
    }
    stack.extend(children.into_iter().rev());
}

/// Pushes the children of `expr` so they pop in left-to-right source order.
fn push_expr_children<'e>(expr: &'e Expr, stack: &mut Vec<OldWalk<'e>>) {
    let mut children: Vec<OldWalk<'e>> = Vec::new();
    match expr {
        Expr::UnitWrap { expr: inner, .. }
        | Expr::Cast { expr: inner, .. }
        | Expr::Unary { expr: inner, .. }
        | Expr::FieldAccess { base: inner, .. }
        | Expr::Try { expr: inner, .. }
        | Expr::Old { expr: inner, .. } => children.push(OldWalk::Expr(inner)),
        Expr::Binary { lhs, rhs, .. } => children.extend([OldWalk::Expr(lhs), OldWalk::Expr(rhs)]),
        Expr::Call { args, .. } => children.extend(args.iter().map(|arg| OldWalk::Expr(&arg.expr))),
        Expr::MethodCall { receiver, args, .. } => {
            children.push(OldWalk::Expr(receiver));
            children.extend(args.iter().map(|arg| OldWalk::Expr(&arg.expr)));
        }
        Expr::If { cond, then_body, else_body, .. } => {
            children.push(OldWalk::Expr(cond));
            children.extend(then_body.iter().chain(else_body.iter()).map(OldWalk::Stmt));
        }
        Expr::Match { scrutinee, arms, .. } => {
            children.push(OldWalk::Expr(scrutinee));
            children.extend(arms.iter().flat_map(|arm| arm.body.iter()).map(OldWalk::Stmt));
        }
        Expr::ArrayLit { elements, .. } => children.extend(elements.iter().map(OldWalk::Expr)),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => {}
    }
    stack.extend(children.into_iter().rev());
}

/// Collects every outermost `Expr::Old` node inside `ContractClause::Ensures` clauses
/// (including those inside `if` / `match` branch bodies) in deterministic declaration and
/// left-to-right pre-order.
// @sace-calls push_expr_children
// @sace-calls push_stmt_children
#[must_use]
pub(crate) fn collect_old_exprs(contracts: &[ContractClause]) -> Vec<(usize, &Expr)> {
    let mut out = Vec::new();
    let mut stack: Vec<OldWalk<'_>> = Vec::new();
    for clause in contracts {
        let ContractClause::Ensures(root, _) = clause else {
            continue;
        };
        stack.push(OldWalk::Expr(root));
        while let Some(node) = stack.pop() {
            match node {
                OldWalk::Expr(expr @ Expr::Old { expr: inner, .. }) => out.push((old_expr_key(expr), inner.as_ref())),
                OldWalk::Expr(expr) => push_expr_children(expr, &mut stack),
                OldWalk::Stmt(stmt) => push_stmt_children(stmt, &mut stack),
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

    /// True when the function has at least one `ensures` clause.
    pub(crate) fn has_ensures(&self) -> bool {
        self.contracts.iter().any(|c| matches!(c, ContractClause::Ensures(..)))
    }

    /// Captures all `old(...)` snapshots referenced by `ensures` clauses at function entry
    /// (after all `requires` checks have succeeded). A snapshot owns its value (borrowed `Own`
    /// handles are deep-cloned) and the function scope drops it after the `ensures` checks.
    // @sace-calls infer_type
    // @sace-calls own_agg_sink
    // @sace-calls own_register_slot
    // @sace-calls own_scalar_sink
    pub fn capture_old_snapshots(&mut self) -> Result<(), JitError> {
        let old_exprs = collect_old_exprs(self.contracts);
        if old_exprs.is_empty() {
            return Ok(());
        }
        self.in_old_capture = true;
        let res = (|| -> Result<(), JitError> {
            for (key, inner) in old_exprs {
                let ty = self.infer_type(inner);
                let slot = match self.expr_aggregate_kind(inner) {
                    Some(kind) => {
                        let (stack_slot, dst) = self.alloc_record_slot(self.agg_size(&kind));
                        self.lower_agg_into(inner, &kind, dst)?;
                        if let Some(ty) = &ty {
                            self.own_agg_sink(inner, ParamMode::Read, ty, dst)?;
                        }
                        super::arrays::agg_local(kind, SlotAddr::Stack(stack_slot))
                    }
                    None => {
                        let (val, scalar) = self.lower_scalar_expr(inner)?;
                        let val = self.own_scalar_sink(inner, ParamMode::Read, val)?;
                        let var = self.builder.declare_var(clif_type_of(scalar));
                        self.builder.def_var(var, val);
                        LocalSlot::Scalar { var, ty: scalar }
                    }
                };
                if let Some(ty) = &ty {
                    self.own_register_slot("old(...)", ty, &slot)?;
                }
                self.old_slots.insert(key, slot);
            }
            Ok(())
        })();
        self.in_old_capture = false;
        res
    }

    /// Evaluates every `ensures` clause in declaration order at function exit, binding
    /// `result` to the return value (or `sret` aggregate) and evaluating `old(...)` via
    /// entry snapshots. Parameters and `result` keep their declared source types.
    // @sace-calls has_ensures
    pub fn emit_ensures(&mut self, ret_val: Value) -> Result<(), JitError> {
        if !self.has_ensures() {
            return Ok(());
        }

        let result_slot = if let Some(sret) = self.sret_ptr {
            let ptr_var = self.builder.declare_var(self.env.ptr_ty);
            self.builder.def_var(ptr_var, sret);
            match &self.ret_ty {
                JitType::Scalar(ty) => LocalSlot::Scalar { var: ptr_var, ty: *ty },
                agg => super::arrays::agg_local(agg.clone(), SlotAddr::Ptr(ptr_var)),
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
        let contract_types: BTreeMap<String, sal_core::ast::TypeExpr> = match self.env.fn_sigs.get(self.fn_name) {
            Some(sig) => sig.params.iter().map(|p| (p.name.clone(), p.ty.clone())).chain([("result".to_string(), sig.ret.clone())]).collect(),
            None => self.local_types.clone(),
        };
        let saved_locals = std::mem::replace(&mut self.locals, contract_locals);
        let saved_types = std::mem::replace(&mut self.local_types, contract_types);
        let res = (|| -> Result<(), JitError> {
            for clause in self.contracts {
                if let ContractClause::Ensures(expr, _) = clause {
                    self.emit_contract_assert(expr)?;
                }
            }
            Ok(())
        })();
        self.locals = saved_locals;
        self.local_types = saved_types;
        res
    }
}
