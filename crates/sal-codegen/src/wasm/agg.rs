//! Chained field place resolution, scalar `edit` argument lowering, and
//! value-semantic nested `Record`/`Choice` lowering for WebAssembly 1.0.

use super::decimal::decimal_builtin_spec;
use super::encode::ValType;
use super::lower::{Binding, MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, emit_narrow_mask, wasm_val_type};
use super::{AggKind, FieldSlot, RetShape, WasmError, WasmType};
use sal_core::ast::{BinOp, CallArg, Expr, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

impl<'a> WasmEmitter<'a> {
    // @sace-calls infer_compound_type
    pub fn infer_expr_type(&self, expr: &Expr) -> Option<WasmType> {
        if let Some(ty) = self.infer_compound_type(expr) {
            return Some(ty);
        }
        match expr {
            Expr::Var(name, _) => match self.bindings.get(name) {
                Some(Binding::Scalar { scalar, .. } | Binding::EditScalar { scalar, .. }) => {
                    Some(WasmType::Scalar(*scalar))
                }
                Some(Binding::Aggregate { kind, .. }) => Some(WasmType::Agg(kind.clone())),
                None => self
                    .env
                    .variants
                    .get(name)
                    .map(|(cname, _)| WasmType::Agg(AggKind::Choice(cname.clone()))),
            },
            Expr::FieldAccess { base, field, .. } => {
                let WasmType::Agg(AggKind::Record(rname)) = self.infer_expr_type(base)? else {
                    return None;
                };
                self.env
                    .shapes
                    .get(&rname)
                    .and_then(|s| s.fields.get(field))
                    .map(|slot| slot.ty.clone())
            }
            Expr::Call { callee, .. } => {
                if self.env.shapes.contains_key(callee) {
                    return Some(WasmType::Agg(AggKind::Record(callee.clone())));
                }
                if let Some((cname, _)) = self.env.variants.get(callee) {
                    return Some(WasmType::Agg(AggKind::Choice(cname.clone())));
                }
                if let Some(desc) = self.env.fns.get(callee) {
                    return match &desc.ret {
                        RetShape::Scalar(s) => Some(WasmType::Scalar(*s)),
                        RetShape::Sret(k) => Some(WasmType::Agg(k.clone())),
                        RetShape::Void => None,
                    };
                }
                if let Some(spec) = decimal_builtin_spec(callee) {
                    return Some(WasmType::Scalar(spec.ret));
                }
                self.env.extern_fns.get(callee).and_then(|ext| match &ext.ret {
                    RetShape::Scalar(s) => Some(WasmType::Scalar(*s)),
                    RetShape::Sret(k) => Some(WasmType::Agg(k.clone())),
                    RetShape::Void => None,
                })
            }
            Expr::BoolLit(_, _) => Some(WasmType::Scalar(WasmScalar::Bool)),
            Expr::Cast { ty, .. } => self.env.classify_type(ty).ok(),
            Expr::UnitWrap { unit, .. } => self
                .env
                .units
                .get(unit)
                .and_then(|b| self.env.classify_type(b).ok()),
            Expr::Unary { op: UnaryOp::Neg, expr, .. } => self.infer_expr_type(expr),
            Expr::Old { expr: inner, .. } => {
                if let Some(binding) =
                    self.old_bindings.get(&crate::jit::contracts::old_expr_key(expr))
                {
                    match binding {
                        Binding::Scalar { scalar, .. } | Binding::EditScalar { scalar, .. } => {
                            Some(WasmType::Scalar(*scalar))
                        }
                        Binding::Aggregate { kind, .. } => Some(WasmType::Agg(kind.clone())),
                    }
                } else {
                    self.infer_expr_type(inner)
                }
            }
            Expr::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem,
                lhs,
                rhs,
                ..
            } => self.infer_expr_type(lhs).or_else(|| self.infer_expr_type(rhs)),
            _ => None,
        }
    }

    pub fn emit_var_expr(&mut self, name: &str) -> Result<WasmScalar, WasmError> {
        match self.bindings.get(name) {
            Some(Binding::Scalar { idx, scalar }) => {
                let (idx, scalar) = (*idx, *scalar);
                self.code.local_get(idx);
                Ok(scalar)
            }
            Some(Binding::EditScalar { addr_local, scalar }) => {
                let (addr_local, scalar) = (*addr_local, *scalar);
                self.code.local_get(addr_local);
                self.code.load_val(wasm_val_type(scalar), 0);
                if let WasmScalar::Int(w) = scalar
                    && w.bit_width() < 32
                {
                    emit_narrow_mask(&mut self.code, w);
                }
                Ok(scalar)
            }
            None if name == "Unit" => {
                self.code.i64_const(0);
                Ok(WasmScalar::Int(IntWidth::Int64))
            }
            _ => self.fail(format!("cannot evaluate `{name}` as scalar")),
        }
    }

    pub fn emit_edit_scalar_arg(
        &mut self,
        callee: &str,
        expr: &Expr,
        expected: Option<WasmScalar>,
        writebacks: &mut Vec<(u32, u32, WasmScalar)>,
    ) -> Result<(), WasmError> {
        match expr {
            Expr::Var(vname, _) => match self.bindings.get(vname).cloned() {
                Some(Binding::EditScalar { addr_local, scalar }) => {
                    if let Some(exp) = expected
                        && scalar != exp
                    {
                        return self.fail(format!("argument type mismatch calling `{callee}`"));
                    }
                    self.code.local_get(addr_local);
                    Ok(())
                }
                Some(Binding::Scalar { idx, scalar }) => {
                    if let Some(exp) = expected
                        && scalar != exp
                    {
                        return self.fail(format!("argument type mismatch calling `{callee}`"));
                    }
                    let off = self.reserve_frame(8)?;
                    let slot = MemLoc::Frame(off);
                    let eff_off = self.push_loc_base(&slot, 0)?;
                    self.code.local_get(idx);
                    self.code.store_val(wasm_val_type(scalar), eff_off);
                    self.push_mem_addr(&slot)?;
                    writebacks.push((idx, off, scalar));
                    Ok(())
                }
                _ => self.fail(format!(
                    "`edit` scalar `{vname}` calling `{callee}` must be a mutable scalar variable"
                )),
            },
            Expr::FieldAccess { .. } => {
                let (ty, loc) = self.resolve_lvalue_place(expr)?;
                let WasmType::Scalar(fscalar) = ty else {
                    return self.fail(format!("argument type mismatch calling `{callee}`"));
                };
                if let Some(exp) = expected
                    && fscalar != exp
                {
                    return self.fail(format!("argument type mismatch calling `{callee}`"));
                }
                self.push_mem_addr(&loc)
            }
            _ => self.fail(format!("`edit` scalar argument calling `{callee}` must be a mutable place")),
        }
    }

    pub fn emit_scalar_writebacks(
        &mut self,
        writebacks: &[(u32, u32, WasmScalar)],
    ) -> Result<(), WasmError> {
        for &(local_idx, frame_off, scalar) in writebacks {
            let off = self.push_loc_base(&MemLoc::Frame(frame_off), 0)?;
            self.code.load_val(wasm_val_type(scalar), off);
            if let WasmScalar::Int(w) = scalar
                && w.bit_width() < 32
            {
                emit_narrow_mask(&mut self.code, w);
            }
            self.code.local_set(local_idx);
        }
        Ok(())
    }

    pub fn resolve_lvalue_place(&mut self, expr: &Expr) -> Result<(WasmType, MemLoc), WasmError> {
        match expr {
            Expr::Var(vname, _) => match self.bindings.get(vname).cloned() {
                Some(Binding::Aggregate { kind, loc }) => Ok((WasmType::Agg(kind), loc)),
                Some(Binding::EditScalar { addr_local, scalar }) => Ok((
                    WasmType::Scalar(scalar),
                    MemLoc::PtrLocal { idx: addr_local, offset: 0 },
                )),
                _ => self.fail(format!("`{vname}` is not a record or choice place")),
            },
            Expr::FieldAccess { base, field, .. } => {
                let (base_ty, base_loc) = self.resolve_lvalue_place(base)?;
                let WasmType::Agg(AggKind::Record(rname)) = base_ty else {
                    return self.fail(format!("field `.{field}` requires a record base"));
                };
                let Some(slot) = self
                    .env
                    .shapes
                    .get(&rname)
                    .and_then(|s| s.fields.get(field))
                    .cloned()
                else {
                    return self.fail(format!("record `{rname}` has no field `{field}`"));
                };
                Ok((slot.ty, base_loc.add_offset(slot.offset)))
            }
            _ => self.fail("expected a record or choice place"),
        }
    }

    pub fn resolve_rvalue_or_place(&mut self, expr: &Expr) -> Result<(WasmType, MemLoc), WasmError> {
        match expr {
            Expr::Var(vname, _) if self.bindings.contains_key(vname) => {
                self.resolve_lvalue_place(expr)
            }
            Expr::Old { expr: inner, .. } => {
                if let Some(Binding::Aggregate { kind, loc }) =
                    self.old_bindings.get(&crate::jit::contracts::old_expr_key(expr)).cloned()
                {
                    Ok((WasmType::Agg(kind), loc))
                } else if self.in_old_capture {
                    self.resolve_rvalue_or_place(inner)
                } else {
                    self.fail("`old(...)` snapshot is not an aggregate")
                }
            }
            Expr::FieldAccess { base, field, .. } => {
                let (base_ty, base_loc) = self.resolve_rvalue_or_place(base)?;
                let WasmType::Agg(AggKind::Record(rname)) = base_ty else {
                    return self.fail(format!("field `.{field}` requires a record base"));
                };
                let Some(slot) = self
                    .env
                    .shapes
                    .get(&rname)
                    .and_then(|s| s.fields.get(field))
                    .cloned()
                else {
                    return self.fail(format!("record `{rname}` has no field `{field}`"));
                };
                Ok((slot.ty, base_loc.add_offset(slot.offset)))
            }
            _ => {
                let Some(WasmType::Agg(kind)) = self.infer_expr_type(expr) else {
                    return self.fail("expression does not produce an aggregate value");
                };
                let size = self.env.agg_byte_len(&kind)?;
                let tmp = MemLoc::Frame(self.reserve_frame(size)?);
                self.emit_agg_into(expr, &kind, &tmp)?;
                Ok((WasmType::Agg(kind), tmp))
            }
        }
    }

    pub fn copy_bytes(&mut self, src: &MemLoc, dst: &MemLoc, byte_len: u32) -> Result<(), WasmError> {
        let mut off = 0u32;
        while off < byte_len {
            let dst_off = self.push_loc_base(dst, off)?;
            let src_off = self.push_loc_base(src, off)?;
            self.code.load_val(ValType::I64, src_off);
            self.code.store_val(ValType::I64, dst_off);
            off += 8;
        }
        Ok(())
    }

    pub fn write_named_fields(
        &mut self,
        owner: &str,
        fields: &BTreeMap<String, FieldSlot>,
        order: &[(String, FieldSlot)],
        args: &[CallArg],
        dst: &MemLoc,
    ) -> Result<(), WasmError> {
        if args.len() != order.len() {
            return self.fail(format!("`{owner}` field count mismatch"));
        }
        for (idx, arg) in args.iter().enumerate() {
            let slot = match &arg.name {
                Some(fname) => fields.get(fname),
                None => order.get(idx).map(|(_, s)| s),
            };
            let Some(slot) = slot else {
                return self.fail(format!("invalid field initializer for `{owner}`"));
            };
            let slot_loc = dst.add_offset(slot.offset);
            match &slot.ty {
                WasmType::Scalar(scalar) => {
                    let eff_off = self.push_loc_base(&slot_loc, 0)?;
                    let got = self.emit_expr_hint(&arg.expr, Some(*scalar))?;
                    let vty = wasm_val_type(*scalar);
                    if wasm_val_type(got) != vty {
                        return self.fail(format!("field type mismatch constructing `{owner}`"));
                    }
                    self.code.store_val(vty, eff_off);
                }
                WasmType::Agg(sub_kind) => self.emit_agg_into(&arg.expr, sub_kind, &slot_loc)?,
            }
        }
        Ok(())
    }

    pub fn write_variant(
        &mut self,
        choice_name: &str,
        var_idx: usize,
        args: &[CallArg],
        dst: &MemLoc,
    ) -> Result<(), WasmError> {
        let Some(variant) = self
            .env
            .choices
            .get(choice_name)
            .and_then(|c| c.variants.get(var_idx))
            .cloned()
        else {
            return self.fail(format!("unknown variant #{var_idx} in `{choice_name}`"));
        };
        let tag_off = self.push_loc_base(dst, 0)?;
        self.code.i64_const(variant.tag);
        self.code.store_val(ValType::I64, tag_off);
        self.write_named_fields(&variant.name, &variant.fields, &variant.order, args, dst)
    }

    pub fn emit_agg_into(
        &mut self,
        expr: &Expr,
        expected: &AggKind,
        dst: &MemLoc,
    ) -> Result<(), WasmError> {
        // @sace-calls emit_agg_compound
        if self.emit_agg_compound(expr, expected, dst)? {
            return Ok(());
        }
        match (expected, expr) {
            (AggKind::Record(rname), Expr::Call { callee, args, .. }) if callee == rname => {
                let Some(shape) = self.env.shapes.get(rname).cloned() else {
                    return self.fail(format!("unknown record `{rname}`"));
                };
                self.write_named_fields(rname, &shape.fields, &shape.order, args, dst)
            }
            (AggKind::Choice(cname), Expr::Var(vname, _))
                if !self.bindings.contains_key(vname) =>
            {
                let Some((found, var_idx)) = self.env.variants.get(vname).cloned() else {
                    return self.fail(format!("expected choice `{cname}`, got `{vname}`"));
                };
                if found != *cname {
                    return self.fail(format!("variant `{vname}` belongs to `{found}`, not `{cname}`"));
                }
                self.write_variant(&found, var_idx, &[], dst)
            }
            (AggKind::Choice(cname), Expr::Call { callee, args, .. })
                if self.env.variants.contains_key(callee) =>
            {
                let Some((found, var_idx)) = self.env.variants.get(callee).cloned() else {
                    return self.fail(format!("unknown variant `{callee}`"));
                };
                if found != *cname {
                    return self.fail(format!("variant `{callee}` belongs to `{found}`, not `{cname}`"));
                }
                self.write_variant(&found, var_idx, args, dst)
            }
            (_, Expr::Call { callee, args, .. }) => {
                let _ = self.emit_invoke(callee, args, Some(dst))?;
                Ok(())
            }
            (_, Expr::Var(..) | Expr::FieldAccess { .. } | Expr::Old { .. }) => {
                let (got_ty, src_loc) = self.resolve_rvalue_or_place(expr)?;
                if got_ty != WasmType::Agg(expected.clone()) {
                    return self.fail("aggregate type mismatch during copy");
                }
                let size = self.env.agg_byte_len(expected)?;
                self.copy_bytes(&src_loc, dst, size)
            }
            _ => self.fail("unsupported aggregate expression in WebAssembly 1.0"),
        }
    }

    pub fn emit_agg_into_safe(
        &mut self,
        expr: &Expr,
        expected: &AggKind,
        dst: &MemLoc,
    ) -> Result<(), WasmError> {
        let size = self.env.agg_byte_len(expected)?;
        let tmp = MemLoc::Frame(self.reserve_frame(size)?);
        self.emit_agg_into(expr, expected, &tmp)?;
        self.copy_bytes(&tmp, dst, size)
    }
}
