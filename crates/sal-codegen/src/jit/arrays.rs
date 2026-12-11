//! Fixed-size `Array<T, N>` lowering (contiguous 8-byte-aligned stack slots), bounds-checked
//! `arrayGet` / `arraySet` / `arrayLength`, and generic record / choice / array dispatch.

use super::choice::{copy_slot_bytes, offset_ptr};
use super::layout::jit_type_size;
use super::lower::{FnLowerer, LocalSlot, SlotAddr};
use super::numeric::widen_int_to_i64;
use super::{ClifScalar, JitError, JitType, clif_type_of, jit_type_of, scalar_of_type_expr};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, TrapCode, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{BinOp, CallArg, Expr, Pattern, Stmt};
use sal_core::numeric::IntWidth;

/// True for a plain local or a field chain rooted at one: evaluating it has no effects.
pub(crate) fn is_pure_place(expr: &Expr) -> bool {
    match expr {
        Expr::Var(..) => true,
        Expr::FieldAccess { base, .. } => is_pure_place(base),
        _ => false,
    }
}

/// The local slot holding an aggregate of kind `kind` at `addr`.
pub fn agg_local(kind: JitType, addr: SlotAddr) -> LocalSlot {
    match kind {
        JitType::Record(rec_name) => LocalSlot::Record { rec_name, addr },
        JitType::Choice(choice_name) => LocalSlot::Choice { choice_name, addr },
        ty => LocalSlot::Array { ty, addr },
    }
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls jit_type_size
    pub fn agg_size(&self, ty: &JitType) -> u32 {
        jit_type_size(ty, self.env.records, self.env.choices)
    }

    /// Writes the aggregate value of `expr` (a record, choice or array) into `dst`.
    // @sace-calls lower_array_into
    pub fn lower_agg_into(&mut self, expr: &Expr, target: &JitType, dst: Value) -> Result<(), JitError> {
        match target {
            JitType::Record(rec_name) => self.lower_record_into(expr, rec_name, dst),
            JitType::Choice(choice_name) => self.lower_choice_into(expr, choice_name, dst),
            JitType::Array(..) => self.lower_array_into(expr, target, dst),
            JitType::Scalar(_) => self.err("invalid aggregate destination type"),
        }
    }

    /// Aggregate forms shared by every aggregate kind: `if` / `match` expressions and
    /// `arrayGet` of an aggregate element. Returns `false` when `expr` is none of them.
    // @sace-calls array_elem_addr
    // @sace-calls is_view_ctor
    // @sace-calls lower_branch_into
    // @sace-calls lower_unbox_into
    // @sace-calls lower_view_into
    pub fn lower_agg_common(&mut self, expr: &Expr, target: &JitType, dst: Value) -> Result<bool, JitError> {
        match expr {
            Expr::If { .. } | Expr::Match { .. } => self.lower_branch_into(expr, target, dst)?,
            Expr::Call { callee, args, .. } if callee == "unbox" && self.is_intrinsic(callee) => self.lower_unbox_into(args, target, dst)?,
            Expr::Call { callee, args, .. } if super::slices::is_view_ctor(callee) && self.is_intrinsic(callee) => {
                self.lower_view_into(callee, args, dst)?;
            }
            Expr::Call { callee, args, .. } if callee == "arrayGet" && self.is_intrinsic(callee) => {
                let (addr, kind) = self.array_elem_addr(args, true)?;
                if kind != *target {
                    return self.err(format!("`arrayGet` element is {kind:?}, expected {target:?}"));
                }
                copy_slot_bytes(self.builder, addr, dst, self.agg_size(target));
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    // @sace-calls array_base
    // @sace-calls lower_agg_common
    // @sace-calls store_field_value
    fn lower_array_into(&mut self, expr: &Expr, target: &JitType, dst: Value) -> Result<(), JitError> {
        let JitType::Array(elem, len) = target else {
            return self.err("expected an array destination");
        };
        if self.lower_agg_common(expr, target, dst)? {
            return Ok(());
        }
        let src = match expr {
            Expr::ArrayLit { elements, .. } => {
                if u32::try_from(elements.len()).ok() != Some(*len) {
                    return self.err(format!("array literal has {} element(s), expected {len}", elements.len()));
                }
                let stride = self.agg_size(elem);
                for (idx, element) in elements.iter().enumerate() {
                    let Some(off) = u32::try_from(idx).ok().and_then(|i| i.checked_mul(stride)).and_then(|o| i32::try_from(o).ok())
                    else {
                        return self.err("array element offset overflow");
                    };
                    let arg = CallArg { mode: sal_core::ast::ParamMode::Read, name: None, expr: element.clone(), span: element.span() };
                    self.store_field_value("Array", "element", off, elem, &arg, dst)?;
                }
                return Ok(());
            }
            Expr::Call { callee, args, .. } if self.env.fn_sigs.contains_key(callee) => {
                let _ = self.lower_fn_call(callee, args, Some(dst))?;
                return Ok(());
            }
            Expr::UnitWrap { expr: inner, .. } => return self.lower_array_into(inner, target, dst),
            Expr::Old { expr: inner, .. } => match self.old_slots.get(&super::contracts::old_expr_key(expr)).cloned() {
                Some(LocalSlot::Array { addr, .. }) => self.record_addr_val(&addr),
                _ if self.in_old_capture => return self.lower_array_into(inner, target, dst),
                _ => return self.err("`old(...)` is only valid inside `ensures` contracts"),
            },
            _ => self.array_base(expr, true)?.0,
        };
        copy_slot_bytes(self.builder, src, dst, self.agg_size(target));
        Ok(())
    }

    /// Base address and `Array` type of an array place (or, with `allow_temp`, of any array value).
    // @sace-calls array_elem_addr
    // @sace-calls lower_array_into
    pub(crate) fn array_base(&mut self, expr: &Expr, allow_temp: bool) -> Result<(Value, JitType), JitError> {
        match expr {
            Expr::Var(name, _) => {
                if let Some(LocalSlot::Array { ty, addr }) = self.locals.get(name).cloned() {
                    return Ok((self.record_addr_val(&addr), ty));
                }
            }
            Expr::FieldAccess { base, field, .. } => {
                if let Some((ptr, off, kind @ JitType::Array(..))) = self.resolve_field_place(base, field, allow_temp)? {
                    return Ok((offset_ptr(self.builder, ptr, off), kind));
                }
            }
            Expr::Call { callee, args, .. } if callee == "arrayGet" && self.is_intrinsic(callee) => {
                let (addr, kind) = self.array_elem_addr(args, allow_temp)?;
                if matches!(kind, JitType::Array(..)) {
                    return Ok((addr, kind));
                }
            }
            Expr::UnitWrap { expr: inner, .. } => return self.array_base(inner, allow_temp),
            _ => {}
        }
        if allow_temp && let Some(kind @ JitType::Array(..)) = self.expr_aggregate_kind(expr) {
            let (_, tmp) = self.alloc_record_slot(self.agg_size(&kind));
            self.lower_array_into(expr, &kind, tmp)?;
            return Ok((tmp, kind));
        }
        self.err("expected a fixed-size array place")
    }

    /// `Int`, `Int32` or `UInt32` index widened to `i64` (sign- or zero-extended).
    fn lower_array_index(&mut self, idx: &Expr) -> Result<Value, JitError> {
        let (val, scalar) = self.lower_scalar_expr_hint(idx, Some(ClifScalar::Int(IntWidth::Int64)))?;
        match scalar {
            ClifScalar::Int(IntWidth::Int64 | IntWidth::Int32 | IntWidth::UInt32) => Ok(widen_int_to_i64(self.builder, val, scalar)),
            other => self.err(format!("array index must be `Int`, `Int32` or `UInt32`, got {other:?}")),
        }
    }

    /// Traps unless `0 <= idx64 < N` (one unsigned compare), then returns the element address.
    fn checked_elem_addr(&mut self, base: Value, arr: &JitType, idx64: Value) -> Result<(Value, JitType), JitError> {
        let JitType::Array(elem, len) = arr else {
            return self.err("indexing a non-array value");
        };
        let oob = self.builder.ins().icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, idx64, i64::from(*len));
        self.trap_if(oob, TrapCode::HEAP_OUT_OF_BOUNDS)?;
        let stride = i64::from(self.agg_size(elem));
        let mut off = self.builder.ins().imul_imm_s(idx64, stride);
        if self.env.ptr_ty != types::I64 {
            off = self.builder.ins().ireduce(self.env.ptr_ty, off);
        }
        Ok((self.builder.ins().iadd(base, off), (**elem).clone()))
    }

    // @sace-calls array_base
    // @sace-calls lower_array_index
    // @sace-calls checked_elem_addr
    fn array_elem_addr(&mut self, args: &[CallArg], allow_temp: bool) -> Result<(Value, JitType), JitError> {
        let [arr, idx] = args else {
            return self.err(format!("`arrayGet` expects 2 argument(s), got {}", args.len()));
        };
        let (base, ty) = self.array_base(&arr.expr, allow_temp)?;
        let idx64 = self.lower_array_index(&idx.expr)?;
        self.checked_elem_addr(base, &ty, idx64)
    }

    // @sace-calls array_elem_addr
    pub fn lower_array_get(&mut self, args: &[CallArg]) -> Result<(Value, ClifScalar), JitError> {
        let (addr, kind) = self.array_elem_addr(args, true)?;
        let JitType::Scalar(scalar) = kind else {
            return self.err("aggregate `arrayGet` element used as a scalar");
        };
        Ok((self.builder.ins().load(clif_type_of(scalar), MemFlagsData::trusted(), addr, 0), scalar))
    }

    /// `arraySet(edit xs, i, v)`: evaluates the place, index and value left to right, then
    /// bounds-checks and stores in place (through `edit` pointers and record fields too).
    // @sace-calls array_base
    // @sace-calls lower_array_index
    // @sace-calls checked_elem_addr
    pub fn lower_array_set(&mut self, args: &[CallArg]) -> Result<(Value, ClifScalar), JitError> {
        let [arr, idx, value] = args else {
            return self.err(format!("`arraySet` expects 3 argument(s), got {}", args.len()));
        };
        let (base, ty) = self.array_base(&arr.expr, false)?;
        let JitType::Array(elem, _) = &ty else {
            return self.err("`arraySet` expects a fixed-size array");
        };
        let elem = (**elem).clone();
        let idx64 = self.lower_array_index(&idx.expr)?;
        if let JitType::Scalar(scalar) = elem {
            let (val, _) = self.lower_scalar_expr_hint(&value.expr, Some(scalar))?;
            if self.builder.func.dfg.value_type(val) != clif_type_of(scalar) {
                return self.err(format!("`arraySet` value expects {scalar:?}"));
            }
            let (addr, _) = self.checked_elem_addr(base, &ty, idx64)?;
            self.builder.ins().store(MemFlagsData::trusted(), val, addr, 0);
        } else {
            let size = self.agg_size(&elem);
            let (_, tmp) = self.alloc_record_slot(size);
            self.lower_agg_into(&value.expr, &elem, tmp)?;
            let (addr, _) = self.checked_elem_addr(base, &ty, idx64)?;
            copy_slot_bytes(self.builder, tmp, addr, size);
        }
        Ok((self.builder.ins().iconst(types::I64, 0), ClifScalar::Handle))
    }

    /// `arrayLength(xs)`: the static `N`, after evaluating any operand that is not a plain
    /// local / field place (so its traps, effects and early exits still happen).
    // @sace-calls is_pure_place
    pub fn lower_array_length(&mut self, args: &[CallArg]) -> Result<(Value, ClifScalar), JitError> {
        let [arr] = args else {
            return self.err(format!("`arrayLength` expects 1 argument(s), got {}", args.len()));
        };
        let Some(kind @ JitType::Array(_, len)) = self.expr_aggregate_kind(&arr.expr) else {
            return self.err("`arrayLength` expects a fixed-size array");
        };
        if !is_pure_place(&arr.expr) {
            let (_, tmp) = self.alloc_record_slot(self.agg_size(&kind));
            self.lower_agg_into(&arr.expr, &kind, tmp)?;
        }
        Ok((self.builder.ins().iconst(types::I64, i64::from(len)), ClifScalar::Int(IntWidth::Int64)))
    }

    /// Aggregate kind of array literals, aggregate `arrayGet` elements and `if` / `match`
    /// expressions (from their first value branch); `None` for every other expression.
    // @sace-calls body_tail_kind
    // @sace-calls infer_type
    // @sace-calls is_view_ctor
    // @sace-calls peek_scalar
    pub fn compound_aggregate_kind(&self, expr: &Expr) -> Option<JitType> {
        match expr {
            Expr::ArrayLit { elements, .. } => {
                let elem = match self.expr_aggregate_kind(elements.first()?) {
                    Some(kind) => kind,
                    None => JitType::Scalar(elements.iter().find_map(|e| self.peek_scalar(e)).unwrap_or(
                        if elements.iter().any(super::checked::is_float_lit_expr) { ClifScalar::F64 } else { ClifScalar::Int(IntWidth::Int64) },
                    )),
                };
                Some(JitType::Array(Box::new(elem), u32::try_from(elements.len()).ok()?))
            }
            Expr::Call { callee, args, .. } if callee == "arrayGet" && self.is_intrinsic(callee) => {
                match self.expr_aggregate_kind(&args.first()?.expr)? {
                    JitType::Array(elem, _) if !matches!(*elem, JitType::Scalar(_)) => Some(*elem),
                    _ => None,
                }
            }
            Expr::Call { callee, .. } if super::slices::is_view_ctor(callee) && self.is_intrinsic(callee) => {
                Some(JitType::Record(super::slices::SLICE_RECORD.to_string()))
            }
            Expr::Call { callee, .. } if callee == "unbox" && self.is_intrinsic(callee) => {
                let ty = self.infer_type(expr)?;
                Some(jit_type_of(&ty, self.env.units, self.env.records, self.env.choices)).filter(|k| !matches!(k, JitType::Scalar(_)))
            }
            Expr::If { then_body, else_body, .. } => {
                self.body_tail_kind(then_body, &[]).or_else(|| self.body_tail_kind(else_body, &[]))
            }
            Expr::Match { scrutinee, arms, .. } => {
                let choice = match self.expr_aggregate_kind(scrutinee) {
                    Some(JitType::Choice(choice_name)) => self.env.choices.get(&choice_name),
                    _ => None,
                };
                arms.iter().find_map(|arm| {
                    let payload: Vec<(&str, JitType)> = match (&arm.pattern, choice) {
                        (Pattern::Variant { name, bindings }, Some(layout)) => layout
                            .variants
                            .iter()
                            .find(|v| v.name == *name)
                            .map(|v| bindings.iter().map(String::as_str).zip(v.fields.iter().map(|f| f.kind.clone())).collect())
                            .unwrap_or_default(),
                        _ => Vec::new(),
                    };
                    self.body_tail_kind(&arm.body, &payload)
                })
            }
            _ => None,
        }
    }

    /// Aggregate kind of a branch body's trailing value. A trailing variable resolves through
    /// the body's own `let`s (innermost first), then the arm's `payload` bindings, and only
    /// then the enclosing locals, so shadowing scalars and payload-bound aggregates are typed.
    // @sace-calls bound_kind_in
    fn body_tail_kind(&self, body: &[Stmt], payload: &[(&str, JitType)]) -> Option<JitType> {
        let (Stmt::Expr { expr, .. }, init) = body.split_last()? else {
            return None;
        };
        match expr {
            Expr::Var(name, _) => match self.bound_kind_in(init, name, payload) {
                Some(kind) => kind,
                None => self.expr_aggregate_kind(expr),
            },
            _ => self.expr_aggregate_kind(expr),
        }
    }

    /// `Some(kind)` when `name` is bound by one of `stmts` (innermost first) or by `payload`
    /// (`kind` is `None` for a scalar binding); `None` when it names an enclosing local.
    // @sace-calls bound_kind_in
    fn bound_kind_in(&self, stmts: &[Stmt], name: &str, payload: &[(&str, JitType)]) -> Option<Option<JitType>> {
        for (idx, stmt) in stmts.iter().enumerate().rev() {
            let Stmt::Let { name: bound, ty, value, .. } = stmt else {
                continue;
            };
            if bound != name {
                continue;
            }
            let kind = match (ty, value) {
                (Some(ty), _) => Some(jit_type_of(ty, self.env.units, self.env.records, self.env.choices)),
                (None, Expr::Var(src, _)) => match self.bound_kind_in(stmts.get(..idx).unwrap_or_default(), src, payload) {
                    Some(kind) => kind,
                    None => self.expr_aggregate_kind(value),
                },
                (None, _) => self.expr_aggregate_kind(value),
            };
            return Some(kind.filter(|k| !matches!(k, JitType::Scalar(_))));
        }
        payload
            .iter()
            .find(|(bound, _)| *bound == name)
            .map(|(_, kind)| Some(kind.clone()).filter(|k| !matches!(k, JitType::Scalar(_))))
    }

    /// Best-effort scalar type of an expression without lowering it (`None` for untyped literals).
    // @sace-calls peek_scalar
    fn peek_scalar(&self, expr: &Expr) -> Option<ClifScalar> {
        match expr {
            Expr::Var(name, _) => match self.locals.get(name)? {
                LocalSlot::Scalar { ty, .. } | LocalSlot::EditScalar { ty, .. } => Some(*ty),
                _ => None,
            },
            Expr::Cast { ty, .. } => Some(scalar_of_type_expr(ty, self.env.units)),
            Expr::UnitWrap { unit, .. } => self.env.units.get(unit).map(|b| scalar_of_type_expr(b, self.env.units)),
            Expr::Unary { expr, .. } => self.peek_scalar(expr),
            Expr::Binary { op, lhs, rhs, .. }
                if op.is_bitwise() || matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) =>
            {
                self.peek_scalar(lhs).or_else(|| self.peek_scalar(rhs))
            }
            Expr::FieldAccess { base, field, .. } => match self.expr_aggregate_kind(base)? {
                JitType::Record(rec_name) => match &self.env.records.get(&rec_name)?.field_offsets.get(field)?.kind {
                    JitType::Scalar(s) => Some(*s),
                    _ => None,
                },
                _ => None,
            },
            Expr::BoolLit(..) | Expr::Binary { .. } => Some(ClifScalar::Bool),
            Expr::Call { callee, args, .. } => match self.env.fn_sigs.get(callee) {
                Some(sig) => Some(scalar_of_type_expr(&sig.ret, self.env.units)),
                None if callee == "arrayGet" => match self.expr_aggregate_kind(&args.first()?.expr)? {
                    JitType::Array(elem, _) => match *elem {
                        JitType::Scalar(s) => Some(s),
                        _ => None,
                    },
                    _ => None,
                },
                None if matches!(callee.as_str(), "rotateLeft" | "rotateRight") => self.peek_scalar(&args.first()?.expr),
                None => sal_core::checker::builtin_fn_sig(callee).map(|s| scalar_of_type_expr(&s.ret, self.env.units)),
            },
            _ => None,
        }
    }
}
