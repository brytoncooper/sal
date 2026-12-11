//! Runtime enforcement of `requires`, `ensures`, and `old(...)` contracts for WebAssembly 1.0.

use super::lower::{Binding, MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, wasm_val_type};
use super::{WasmError, WasmType};
use crate::jit::contracts::collect_old_exprs;
use sal_core::ast::{ContractClause, Expr};

impl<'a> WasmEmitter<'a> {
    /// Returns `true` when the current function declares at least one `ensures` clause.
    pub fn has_wasm_ensures(&self) -> bool {
        self.contracts
            .iter()
            .any(|clause| matches!(clause, ContractClause::Ensures(..)))
    }

    /// Single choke-point for WASM trap cleanup: releases frame-scoped `Decimal128`
    /// handles (when active), restores the linear-memory stack pointer, and traps.
    pub fn emit_wasm_trap_cleanup(&mut self) {
        if let Some(mark) = self.dec_mark {
            self.code.local_get(mark);
            self.code.i64_const(-1);
            self.call_rt("sal_rt_dec_release_from");
            self.code.drop_();
        }
        self.restore_stack();
        self.code.unreachable();
    }

    /// Emits `if (!cond) { emit_wasm_trap_cleanup() }` for a contract predicate.
    fn emit_wasm_contract_trap_if_false(&mut self, expr: &Expr) -> Result<(), WasmError> {
        let got = self.emit_expr_hint(expr, Some(WasmScalar::Bool))?;
        if wasm_val_type(got) != super::encode::ValType::I64 {
            return self.fail("contract clause must evaluate to Bool");
        }
        // `i64.eqz` yields i32(1) when the Bool condition is false (0).
        self.code.op(0x50);
        self.code.if_void();
        self.emit_wasm_trap_cleanup();
        self.code.end();
        Ok(())
    }

    /// Evaluates every `requires` clause in declaration order at function entry.
    pub fn emit_wasm_requires(&mut self) -> Result<(), WasmError> {
        for clause in self.contracts {
            if let ContractClause::Requires(expr, _) = clause {
                self.emit_wasm_contract_trap_if_false(expr)?;
            }
        }
        Ok(())
    }

    /// Captures all `old(...)` snapshots referenced by `ensures` clauses at function entry
    /// (after all `requires` checks have succeeded).
    pub fn capture_wasm_old_snapshots(&mut self) -> Result<(), WasmError> {
        let old_exprs = collect_old_exprs(self.contracts);
        if old_exprs.is_empty() {
            return Ok(());
        }
        self.in_old_capture = true;
        let res = (|| -> Result<(), WasmError> {
            for (key, inner) in old_exprs {
                let binding = match self.infer_expr_type(inner) {
                    Some(WasmType::Agg(kind)) => {
                        let size = self.env.agg_byte_len(&kind)?;
                        let loc = MemLoc::Frame(self.reserve_frame(size)?);
                        self.emit_agg_into(inner, &kind, &loc)?;
                        Binding::Aggregate { kind, loc }
                    }
                    _ => {
                        let scalar = self.emit_expr(inner)?;
                        let idx = self.fresh_local(wasm_val_type(scalar));
                        self.code.local_set(idx);
                        Binding::Scalar { idx, scalar }
                    }
                };
                self.old_bindings.insert(key, binding);
            }
            Ok(())
        })();
        self.in_old_capture = false;
        res
    }

    /// Evaluates every `ensures` clause in declaration order at function exit, binding
    /// `result` (when non-void) to the return value and resolving `old(...)` via entry snapshots.
    pub fn emit_wasm_ensures(
        &mut self,
        result_binding: Option<Binding>,
    ) -> Result<(), WasmError> {
        if !self.has_wasm_ensures() {
            return Ok(());
        }
        let mut contract_bindings = self.param_bindings.clone();
        if let Some(binding) = result_binding {
            contract_bindings.insert("result".to_string(), binding);
        }
        let saved = std::mem::replace(&mut self.bindings, contract_bindings);
        let res = (|| -> Result<(), WasmError> {
            for clause in self.contracts {
                if let ContractClause::Ensures(expr, _) = clause {
                    self.emit_wasm_contract_trap_if_false(expr)?;
                }
            }
            Ok(())
        })();
        self.bindings = saved;
        res
    }
}
