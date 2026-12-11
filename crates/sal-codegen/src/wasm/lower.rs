//! SAL binding, stack-frame aggregate layout, mutation, and function lowering entry to WebAssembly 1.0.

use super::encode::{CodeBuf, RawFuncBody, SP_GLOBAL_IDX, STACK_INIT_BYTES, ValType};
use super::numeric::{WasmScalar, emit_narrow_mask, wasm_val_type};
use super::{AggKind, FnDescriptor, RetShape, WasmEnv, WasmError, WasmType};
use sal_core::ast::{Expr, ParamMode, Pattern, Stmt, TypeExpr};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub(super) enum MemLoc {
    Frame(u32),
    PtrLocal { idx: u32, offset: u32 },
}

impl MemLoc {
    pub fn add_offset(&self, delta: u32) -> Self {
        match *self {
            Self::Frame(off) => Self::Frame(off + delta),
            Self::PtrLocal { idx, offset } => Self::PtrLocal { idx, offset: offset + delta },
        }
    }
}

#[derive(Debug, Clone)]
pub(super) enum Binding {
    Scalar { idx: u32, scalar: WasmScalar },
    EditScalar { addr_local: u32, scalar: WasmScalar },
    Aggregate { kind: AggKind, loc: MemLoc },
}

pub(super) struct WasmEmitter<'a> {
    pub(super) env: &'a WasmEnv<'a>,
    pub(super) fn_name: &'a str,
    pub(super) ret_shape: RetShape,
    pub(super) code: CodeBuf,
    pub(super) next_local: u32,
    pub(super) extra_locals: Vec<ValType>,
    pub(super) bindings: BTreeMap<String, Binding>,
    pub(super) sret_local: Option<u32>,
    pub(super) frame_ptr: Option<u32>,
    pub(super) saved_sp: Option<u32>,
    pub(super) used_restore: bool,
    pub(super) frame_used: u32,
    pub(super) dec_mark: Option<u32>,
    pub(super) edit_dec_params: Vec<(u32, WasmType)>,
    pub(super) used_imports: BTreeSet<String>,
    pub(super) scratch_i32: Option<(u32, u32)>,
    pub(super) scratch_i64: Option<(u32, u32, u32)>,
    pub(super) contracts: &'a [sal_core::ast::ContractClause],
    pub(super) param_bindings: BTreeMap<String, Binding>,
    pub(super) old_bindings: BTreeMap<usize, Binding>,
    pub(super) in_old_capture: bool,
    /// Enclosing loops as `(break block depth, continue block depth)` in `code.depth()` terms.
    pub(super) loop_stack: Vec<(u32, u32)>,
}

impl<'a> WasmEmitter<'a> {
    pub fn fail<T>(&self, msg: impl Into<String>) -> Result<T, WasmError> {
        Err(WasmError::Lower {
            function: self.fn_name.to_string(),
            message: msg.into(),
        })
    }

    pub fn fresh_local(&mut self, ty: ValType) -> u32 {
        let idx = self.next_local;
        self.next_local += 1;
        self.extra_locals.push(ty);
        idx
    }

    pub fn call_rt(&mut self, sym: &str) {
        self.used_imports.insert(sym.to_string());
        self.code.call_import(sym);
    }

    pub fn scratch_i32_pair(&mut self) -> (u32, u32) {
        if let Some(pair) = self.scratch_i32 {
            return pair;
        }
        let a = self.fresh_local(ValType::I32);
        let b = self.fresh_local(ValType::I32);
        self.scratch_i32 = Some((a, b));
        (a, b)
    }

    pub fn scratch_i64_triple(&mut self) -> (u32, u32, u32) {
        if let Some(triple) = self.scratch_i64 {
            return triple;
        }
        let a = self.fresh_local(ValType::I64);
        let b = self.fresh_local(ValType::I64);
        let c = self.fresh_local(ValType::I64);
        self.scratch_i64 = Some((a, b, c));
        (a, b, c)
    }

    pub fn reserve_frame(&mut self, bytes: u32) -> Result<u32, WasmError> {
        if self.frame_ptr.is_none() {
            self.frame_ptr = Some(self.fresh_local(ValType::I32));
        }
        if self.saved_sp.is_none() {
            return self.fail("missing saved stack pointer for stack frame allocation");
        }
        let offset = self.frame_used;
        let next = offset.checked_add(bytes).ok_or_else(|| WasmError::Lower {
            function: self.fn_name.to_string(),
            message: "stack frame overflow during WASM aggregate allocation".to_string(),
        })?;
        if (STACK_INIT_BYTES as u32) < next {
            return self.fail("stack frame exceeds 64 KiB WebAssembly stack capacity");
        }
        self.frame_used = next;
        Ok(offset)
    }

    pub fn restore_stack(&mut self) {
        if let Some(saved) = self.saved_sp {
            self.used_restore = true;
            self.code.local_get(saved);
            self.code.global_set(SP_GLOBAL_IDX);
        }
    }

    pub fn push_loc_base(&mut self, loc: &MemLoc, slot_off: u32) -> Result<u32, WasmError> {
        match *loc {
            MemLoc::PtrLocal { idx, offset } => {
                self.code.local_get(idx);
                Ok(offset + slot_off)
            }
            MemLoc::Frame(base_off) => {
                let Some(fp) = self.frame_ptr else {
                    return self.fail("missing frame pointer for stack aggregate");
                };
                self.code.local_get(fp);
                Ok(base_off + slot_off)
            }
        }
    }

    pub fn push_mem_addr(&mut self, loc: &MemLoc) -> Result<(), WasmError> {
        let off = self.push_loc_base(loc, 0)?;
        if 0 < off {
            self.code.i32_const(off as i32);
            self.code.op(0x6A);
        }
        Ok(())
    }

    pub fn emit_binding(
        &mut self,
        name: &str,
        declared_ty: Option<&TypeExpr>,
        value: &Expr,
    ) -> Result<(), WasmError> {
        let agg_kind = declared_ty
            .and_then(|ty| self.env.lookup_agg(ty))
            .or_else(|| match self.infer_expr_type(value) {
                Some(WasmType::Agg(kind)) => Some(kind),
                _ => None,
            });
        if let Some(kind) = agg_kind {
            let size = self.env.agg_byte_len(&kind)?;
            let loc = MemLoc::Frame(self.reserve_frame(size)?);
            self.emit_agg_into(value, &kind, &loc)?;
            self.bindings.insert(name.to_string(), Binding::Aggregate { kind, loc });
            return Ok(());
        }
        let hint = match declared_ty {
            Some(ty) => match self.env.scalar_kind(ty) {
                Some(s) => Some(s),
                None => {
                    return self.fail(format!(
                        "unsupported local binding type `{ty}` for `{name}` in WebAssembly 1.0"
                    ));
                }
            },
            None => None,
        };
        let scalar = self.emit_expr_hint(value, hint)?;
        let final_scalar = hint.unwrap_or(scalar);
        if wasm_val_type(scalar) != wasm_val_type(final_scalar) {
            return self.fail(format!("type mismatch binding `{name}`"));
        }
        let idx = self.fresh_local(wasm_val_type(final_scalar));
        self.code.local_set(idx);
        self.bindings
            .insert(name.to_string(), Binding::Scalar { idx, scalar: final_scalar });
        Ok(())
    }

        pub fn emit_mutation(&mut self, target: &Expr, value: &Expr) -> Result<(), WasmError> {
        match target {
            Expr::Var(vname, _) => match self.bindings.get(vname).cloned() {
                Some(Binding::Scalar { idx, scalar }) => {
                    let got = self.emit_expr_hint(value, Some(scalar))?;
                    if wasm_val_type(got) != wasm_val_type(scalar) {
                        return self.fail(format!("type mismatch assigning to `{vname}`"));
                    }
                    self.code.local_set(idx);
                    Ok(())
                }
                Some(Binding::EditScalar { addr_local, scalar }) => {
                    self.code.local_get(addr_local);
                    let got = self.emit_expr_hint(value, Some(scalar))?;
                    if wasm_val_type(got) != wasm_val_type(scalar) {
                        return self.fail(format!("type mismatch assigning to `{vname}`"));
                    }
                    self.code.store_val(wasm_val_type(scalar), 0);
                    Ok(())
                }
                Some(Binding::Aggregate { kind, loc }) => {
                    self.emit_agg_into_safe(value, &kind, &loc)
                }
                None => self.fail(format!("unknown assignment target `{vname}`")),
            },
            Expr::FieldAccess { field, .. } => {
                let (field_ty, field_loc) = self.resolve_lvalue_place(target)?;
                match field_ty {
                    WasmType::Scalar(scalar) => {
                        let eff_off = self.push_loc_base(&field_loc, 0)?;
                        let got = self.emit_expr_hint(value, Some(scalar))?;
                        if wasm_val_type(got) != wasm_val_type(scalar) {
                            return self.fail(format!("type mismatch assigning field `{field}`"));
                        }
                        self.code.store_val(wasm_val_type(scalar), eff_off);
                        Ok(())
                    }
                    WasmType::Agg(kind) => self.emit_agg_into_safe(value, &kind, &field_loc),
                }
            }
            _ => self.fail("unsupported assignment target in WebAssembly 1.0 backend"),
        }
    }
}

fn expr_uses_agg(env: &WasmEnv<'_>, expr: &Expr) -> bool {
    match expr {
        Expr::FieldAccess { .. } => true,
        Expr::Var(name, _) => env.variants.contains_key(name),
        Expr::Call { callee, args, .. } => {
            matches!(callee.as_str(), "arrayGet" | "arraySet" | "arrayLength")
                || env.shapes.contains_key(callee)
                || env.variants.contains_key(callee)
                || env.fns.get(callee).is_some_and(|d| {
                    matches!(d.ret, RetShape::Sret(_))
                        || d.decl
                            .sig
                            .params
                            .iter()
                            .any(|p| p.mode == ParamMode::Edit || env.lookup_agg(&p.ty).is_some())
                })
                || env.extern_fns.get(callee).is_some_and(|e| {
                    matches!(e.ret, RetShape::Sret(_))
                        || e.sig
                            .params
                            .iter()
                            .any(|p| p.mode == ParamMode::Edit || env.lookup_agg(&p.ty).is_some())
                })
                || args
                    .iter()
                    .any(|a| a.mode == ParamMode::Edit || expr_uses_agg(env, &a.expr))
        }
        Expr::Unary { expr, .. }
        | Expr::UnitWrap { expr, .. }
        | Expr::Cast { expr, .. }
        | Expr::Old { expr, .. } => expr_uses_agg(env, expr),
        Expr::Binary { lhs, rhs, .. } => expr_uses_agg(env, lhs) || expr_uses_agg(env, rhs),
        // Array literals and branch expressions may materialise aggregates in the frame.
        Expr::ArrayLit { .. } | Expr::If { .. } | Expr::Match { .. } => true,
        _ => false,
    }
}

pub fn stmts_use_agg(env: &WasmEnv<'_>, stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Let { ty, value, .. } => {
            ty.as_ref().is_some_and(|t| env.lookup_agg(t).is_some()) || expr_uses_agg(env, value)
        }
        Stmt::Assign { target, value, .. } => {
            expr_uses_agg(env, target) || expr_uses_agg(env, value)
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_uses_agg(env, cond) || stmts_use_agg(env, then_body) || stmts_use_agg(env, else_body)
        }
        Stmt::While { cond, body, .. } => expr_uses_agg(env, cond) || stmts_use_agg(env, body),
        Stmt::ForRange { start, end, body, .. } => {
            expr_uses_agg(env, start) || expr_uses_agg(env, end) || stmts_use_agg(env, body)
        }
        Stmt::Break(_) | Stmt::Continue(_) => false,
        Stmt::Match { scrutinee, arms, .. } => {
            expr_uses_agg(env, scrutinee)
                || arms.iter().any(|a| {
                    matches!(a.pattern, Pattern::Variant { .. }) || stmts_use_agg(env, &a.body)
                })
        }
        Stmt::Return { value, .. } => value.as_ref().is_some_and(|e| expr_uses_agg(env, e)),
        Stmt::Expr { expr, .. } => expr_uses_agg(env, expr),
    })
}

/// Lower a single SAL function declaration into an unresolved WebAssembly 1.0 [`RawFuncBody`].
pub fn lower_wasm_function(
    env: &WasmEnv<'_>,
    desc: &FnDescriptor<'_>,
) -> Result<(RawFuncBody, BTreeSet<String>), WasmError> {
    let mut bindings = BTreeMap::new();
    let mut edit_dec_params = Vec::new();
    let mut code = CodeBuf::new();
    let mut has_agg_param = false;

    for (idx, p) in desc.decl.sig.params.iter().enumerate() {
        let local_idx = idx as u32;
        if let Some(kind) = env.lookup_agg(&p.ty) {
            has_agg_param = true;
            if p.mode == ParamMode::Edit && env.agg_contains_decimal(&kind) {
                edit_dec_params.push((local_idx, WasmType::Agg(kind.clone())));
            }
            bindings.insert(
                p.name.clone(),
                Binding::Aggregate { kind, loc: MemLoc::PtrLocal { idx: local_idx, offset: 0 } },
            );
        } else if p.mode == ParamMode::Edit {
            let scalar = env.scalar_kind(&p.ty).unwrap_or(WasmScalar::Int(IntWidth::Int64));
            if scalar == WasmScalar::Decimal {
                edit_dec_params.push((local_idx, WasmType::Scalar(WasmScalar::Decimal)));
            }
            bindings.insert(
                p.name.clone(),
                Binding::EditScalar { addr_local: local_idx, scalar },
            );
        } else {
            let scalar = env.scalar_kind(&p.ty).unwrap_or(WasmScalar::Int(IntWidth::Int64));
            if let WasmScalar::Int(w) = scalar
                && w.bit_width() < 32
            {
                code.local_get(local_idx);
                emit_narrow_mask(&mut code, w);
                code.local_set(local_idx);
            }
            bindings.insert(p.name.clone(), Binding::Scalar { idx: local_idx, scalar });
        }
    }

    let has_sret = matches!(desc.ret, RetShape::Sret(_));
    let param_count = desc.decl.sig.params.len() as u32;
    let contracts_agg = desc.decl.contracts.iter().any(|c| match c {
        sal_core::ast::ContractClause::Requires(e, _)
        | sal_core::ast::ContractClause::Ensures(e, _) => expr_uses_agg(env, e),
    });
    let may_need_frame =
        has_sret || has_agg_param || stmts_use_agg(env, &desc.decl.body) || contracts_agg;
    let param_bindings = bindings.clone();

    let mut emitter = WasmEmitter {
        env,
        fn_name: &desc.decl.sig.name,
        ret_shape: desc.ret.clone(),
        code,
        next_local: param_count + u32::from(has_sret),
        extra_locals: Vec::new(),
        bindings,
        sret_local: has_sret.then_some(param_count),
        frame_ptr: None,
        saved_sp: None,
        used_restore: false,
        frame_used: 0,
        dec_mark: None,
        edit_dec_params,
        used_imports: BTreeSet::new(),
        scratch_i32: None,
        scratch_i64: None,
        contracts: &desc.decl.contracts,
        param_bindings,
        old_bindings: BTreeMap::new(),
        in_old_capture: false,
        loop_stack: Vec::new(),
    };
    if may_need_frame {
        emitter.saved_sp = Some(emitter.fresh_local(ValType::I32));
    }
    if env.module_uses_decimal {
        emitter.dec_mark = Some(emitter.fresh_local(ValType::I64));
    }
    emitter.emit_body(&desc.decl.body)
}
