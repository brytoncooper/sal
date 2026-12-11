//! LLVM IR expression emission: constants, loads, places, aggregates (by address),
//! user / extern calls (with `sret`), and `sal_rt_*` runtime builtins.

use super::func::FnEmitter;
use super::{LlvmError, by_pointer, callable_symbol, global, llvm_ty, ret_llvm, ret_sig_llvm, scalar_param_llvm};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirPlace, MirType, ScalarRepr, TRAP_OVERFLOW, ViewOp};

/// Integer constant text for `n` in the storage width of `ty` (two's-complement wrapped).
#[allow(clippy::cast_possible_truncation)]
pub(super) fn int_const(n: i128, ty: &MirType) -> String {
    match ty.scalar_repr() {
        Some(ScalarRepr::I8) => (n as i8).to_string(),
        Some(ScalarRepr::I16) => (n as i16).to_string(),
        Some(ScalarRepr::I32) => (n as i32).to_string(),
        _ => (n as i64).to_string(),
    }
}

/// Exact hexadecimal LLVM float constant (valid for `float` when `f` is an exact `f32`).
pub(super) fn float_const(f: f64) -> String {
    format!("0x{:016X}", f.to_bits())
}

pub(super) fn zero_const(ty: &MirType) -> &'static str {
    match ty.scalar_repr() {
        Some(ScalarRepr::F32 | ScalarRepr::F64) => "0.0",
        _ => "0",
    }
}

impl FnEmitter<'_> {
    // @sace-calls rotate
    // @sace-calls array_get_addr
    // @sace-calls bytes_literal
    // @sace-calls own_scalar
    // @sace-calls view_scalar
    /// Emit a scalar expression and return its SSA operand.
    pub fn scalar(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        match &e.kind {
            MirExprKind::Int(n) => Ok(int_const(*n, &e.ty)),
            MirExprKind::Float(f) => Ok(float_const(*f)),
            MirExprKind::Bool(b) => Ok(if *b { "1" } else { "0" }.to_string()),
            MirExprKind::Zero => Ok(zero_const(&e.ty).to_string()),
            MirExprKind::Str(s) => Ok(self.bytes_literal("sal_rt_str_from_utf8", s.as_bytes())),
            MirExprKind::DecLit(raw) => {
                let handle = match raw.parse::<i64>() {
                    Ok(v) => self.rt_call("i64", "sal_rt_dec_from_int", &[("i64", v.to_string())]),
                    Err(_) => self.bytes_literal("sal_rt_dec_from_str", raw.as_bytes()),
                };
                self.check_rt_error();
                Ok(handle)
            }
            MirExprKind::Local(name) => {
                let Some((addr, ty)) = self.locals.get(name).cloned() else {
                    return self.err(format!("unknown local `{name}`"));
                };
                if ty.is_aggregate() {
                    return self.err(format!("aggregate local `{name}` used as a scalar"));
                }
                Ok(self.load(&e.ty, &addr))
            }
            MirExprKind::Field { base, field } => {
                let addr = self.field_addr(base, field)?;
                Ok(self.load(&e.ty, &addr))
            }
            MirExprKind::Unary { op, operand } => self.unary(*op, operand),
            MirExprKind::Rotate { left, value, count } => self.rotate(*left, value, count),
            MirExprKind::ArrayGet { array, index } => {
                let addr = self.array_get_addr(array, index)?;
                Ok(self.load(&e.ty, &addr))
            }
            MirExprKind::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs),
            MirExprKind::Cast(inner) => {
                let v = self.scalar(inner)?;
                self.cast(&v, &inner.ty, &e.ty)
            }
            MirExprKind::Call { callee, args } => self.call(callee, args, None),
            MirExprKind::Runtime { symbol, args, check_error } => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    let v = self.scalar(a)?;
                    vals.push(("i64", self.widen_i64(&v, &a.ty)));
                }
                let raw = self.rt_call("i64", symbol, &vals);
                if *check_error {
                    self.check_rt_error();
                }
                Ok(self.narrow_i64(&raw, &e.ty))
            }
            MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => self.own_scalar(e),
            MirExprKind::View { .. } => self.view_scalar(e),
            MirExprKind::Record { .. } | MirExprKind::Variant { .. } | MirExprKind::ArrayLit(_) => {
                self.err("aggregate constructor used as a scalar")
            }
        }
    }

    /// `i1` truth value of a scalar condition.
    pub fn cond_i1(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        let v = self.scalar(e)?;
        Ok(self.assign(&format!("icmp ne {} {v}, 0", llvm_ty(&e.ty))))
    }

    /// Trap with code 1 if the runtime's sticky arithmetic / bounds error flag is set.
    pub fn check_rt_error(&mut self) {
        let flag = self.rt_call("i64", "sal_rt_take_arith_error", &[]);
        let c = self.assign(&format!("icmp ne i64 {flag}, 0"));
        self.trap_if(&c, TRAP_OVERFLOW);
    }

    /// A scalar of type `ty` as one 64-bit runtime word: integers are sign- / zero-extended,
    /// floats are bit-cast (`Float32` through its zero-extended 32 bits).
    pub fn widen_i64(&mut self, v: &str, ty: &MirType) -> String {
        match ty {
            MirType::Int(w) if w.bit_width() < 64 => {
                let ext = if w.is_signed() { "sext" } else { "zext" };
                self.assign(&format!("{ext} {} {v} to i64", llvm_ty(ty)))
            }
            MirType::Float64 => self.assign(&format!("bitcast double {v} to i64")),
            MirType::Float32 => {
                let bits = self.assign(&format!("bitcast float {v} to i32"));
                self.assign(&format!("zext i32 {bits} to i64"))
            }
            _ => v.to_string(),
        }
    }

    /// A 64-bit runtime word as a scalar of type `ty` (the inverse of [`Self::widen_i64`]).
    pub fn narrow_i64(&mut self, v: &str, ty: &MirType) -> String {
        match ty.scalar_repr() {
            Some(ScalarRepr::I8 | ScalarRepr::I16 | ScalarRepr::I32) => {
                self.assign(&format!("trunc i64 {v} to {}", llvm_ty(ty)))
            }
            Some(ScalarRepr::F64) => self.assign(&format!("bitcast i64 {v} to double")),
            Some(ScalarRepr::F32) => {
                let bits = self.assign(&format!("trunc i64 {v} to i32"));
                self.assign(&format!("bitcast i32 {bits} to float"))
            }
            _ => v.to_string(),
        }
    }

    fn bytes_literal(&mut self, symbol: &str, bytes: &[u8]) -> String {
        let ptr = if bytes.is_empty() { "null".to_string() } else { self.st.string_const(bytes) };
        self.rt_call("i64", symbol, &[("ptr", ptr), ("i64", bytes.len().to_string())])
    }

    pub fn gep(&mut self, base: &str, offset: u32) -> String {
        if offset == 0 {
            return base.to_string();
        }
        self.assign(&format!("getelementptr inbounds i8, ptr {base}, i64 {offset}"))
    }

    pub fn memcpy(&mut self, dst: &str, src: &str, size: u32) {
        self.st.declare("llvm.memcpy.p0.p0.i64", "void", "ptr, ptr, i64, i1");
        self.emit(&format!(
            "call void @\"llvm.memcpy.p0.p0.i64\"(ptr align 8 {dst}, ptr align 8 {src}, i64 {size}, i1 false)"
        ));
    }

    /// Address and type of an assignable place.
    pub fn place_addr(&mut self, place: &MirPlace) -> Result<(String, MirType), LlvmError> {
        let Some((mut addr, mut ty)) = self.locals.get(&place.local).cloned() else {
            return self.err(format!("unknown place root `{}`", place.local));
        };
        let mir = self.mir;
        for field in &place.fields {
            let Some(f) = mir.record_field(&ty, field) else {
                return self.err(format!("unknown field `.{field}`"));
            };
            addr = self.gep(&addr, f.offset);
            ty = f.ty.clone();
        }
        Ok((addr, ty))
    }

    fn field_addr(&mut self, base: &MirExpr, field: &str) -> Result<String, LlvmError> {
        let ptr = self.agg_ptr(base)?;
        let Some(f) = self.mir.record_field(&base.ty, field) else {
            return self.err(format!("unknown field `.{field}`"));
        };
        let offset = f.offset;
        Ok(self.gep(&ptr, offset))
    }

    // @sace-calls array_get_addr
    // @sace-calls slice_get_addr
    /// Address of an aggregate value (an existing place when possible, else a fresh temporary).
    pub fn agg_ptr(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        match &e.kind {
            MirExprKind::Local(name) => match self.locals.get(name) {
                Some((addr, _)) => Ok(addr.clone()),
                None => self.err(format!("unknown local `{name}`")),
            },
            MirExprKind::Field { base, field } => self.field_addr(base, field),
            MirExprKind::ArrayGet { array, index } => self.array_get_addr(array, index),
            MirExprKind::View { op: ViewOp::SliceGet, .. } => self.slice_get_addr(e),
            _ => {
                let tmp = self.alloca(&e.ty);
                self.agg_into(e, &tmp)?;
                Ok(tmp)
            }
        }
    }

    // @sace-calls array_lit_into
    // @sace-calls zero_into
    // @sace-calls own_agg_into
    // @sace-calls view_agg_into
    /// Materialize aggregate expression `e` into the memory at `dst`.
    pub fn agg_into(&mut self, e: &MirExpr, dst: &str) -> Result<(), LlvmError> {
        let mir = self.mir;
        match &e.kind {
            MirExprKind::Record { name, fields } => {
                for (fname, value) in fields {
                    let Some(f) = mir.records.get(name).and_then(|r| r.fields.iter().find(|f| f.name == *fname)) else {
                        return self.err(format!("record `{name}` has no field `{fname}`"));
                    };
                    let at = self.gep(dst, f.offset);
                    self.store_value(&f.ty, value, &at)?;
                }
                Ok(())
            }
            MirExprKind::Variant { choice, tag, fields } => {
                self.emit(&format!("store i64 {tag}, ptr {dst}, align 8"));
                let variant = mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == *tag));
                for (fname, value) in fields {
                    let Some(f) = variant.and_then(|v| v.fields.iter().find(|f| f.name == *fname)) else {
                        return self.err(format!("variant of `{choice}` has no field `{fname}`"));
                    };
                    let at = self.gep(dst, f.offset);
                    self.store_value(&f.ty, value, &at)?;
                }
                Ok(())
            }
            MirExprKind::Call { callee, args } => self.call(callee, args, Some(dst)).map(drop),
            MirExprKind::ArrayLit(elems) => self.array_lit_into(elems, &e.ty, dst),
            MirExprKind::Zero => {
                self.zero_into(dst, mir.size_of(&e.ty));
                Ok(())
            }
            MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::ArrayGet { .. } => {
                let src = self.agg_ptr(e)?;
                self.memcpy(dst, &src, mir.size_of(&e.ty));
                Ok(())
            }
            MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => self.own_agg_into(e, dst),
            MirExprKind::View { .. } => self.view_agg_into(e, dst),
            _ => self.err(format!("expression does not produce aggregate {:?}", e.ty)),
        }
    }

    // @sace-calls callable_symbol
    /// Call a SAL function or extern; aggregate results are written to `sret` (or a temporary).
    pub fn call(&mut self, callee: &str, args: &[MirArg], sret: Option<&str>) -> Result<String, LlvmError> {
        let mir = self.mir;
        let (params, ret, is_extern) = if let Some(f) = mir.function(callee) {
            (&f.params, &f.ret, false)
        } else if let Some(x) = mir.extern_fn(callee) {
            (&x.params, &x.ret, true)
        } else {
            return self.err(format!("call to unknown function `{callee}`"));
        };
        let mut vals = Vec::with_capacity(args.len() + 1);
        for (arg, p) in args.iter().zip(params) {
            let v = match arg {
                MirArg::Place(place) => self.place_addr(place)?.0,
                MirArg::Value(e) if p.ty.is_aggregate() => self.agg_ptr(e)?,
                MirArg::Value(e) => self.scalar(e)?,
            };
            let ty = if by_pointer(p) { "ptr".to_string() } else { scalar_param_llvm(&p.ty) };
            vals.push(format!("{ty} {v}"));
        }
        if ret.is_aggregate() {
            let dst = match sret {
                Some(d) => d.to_string(),
                None => self.alloca(ret),
            };
            vals.push(format!("ptr {dst}"));
        }
        let rty = ret_llvm(ret, is_extern);
        let rsig = ret_sig_llvm(ret, is_extern);
        let call = format!("call {rsig} {}({})", global(&callable_symbol(callee, is_extern)), vals.join(", "));
        let result = if rty == "void" {
            self.emit(&call);
            "0".to_string()
        } else {
            self.assign(&call)
        };
        if is_extern
            && (callee.starts_with("sal_rt_dec_")
                || matches!(
                    callee,
                    "sal_rt_bytes_get"
                        | "sal_rt_list_get"
                        | "sal_rt_map_get"
                        | "sal_rt_pool_get"
                        | "sal_rt_str_byte_at"
                        | "sal_rt_str_slice"
                        | "sal_rt_map_key_at"
                        | "sal_rt_map_val_at"
                        | "sal_rt_set_get_at"
                        | "sal_rt_queue_pop"
                        | "sal_rt_queue_peek"
                ))
        {
            self.check_rt_error();
        }
        Ok(result)
    }
}
