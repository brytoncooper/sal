//! Per-function LLVM IR emission: entry allocas, structured control flow, `Match` dispatch,
//! returns through `sret`, shared trap blocks, and frame-scoped `Decimal128` release.

use super::{LlvmError, ModState, by_pointer, callable_symbol, global, llvm_ty, param_list, ret_llvm, ret_sig_llvm, scalar_bytes};
use sal_core::ast::ParamMode;
use sal_mir::mir::{
    MirArm, MirDecFrame, MirExpr, MirFunction, MirModule, MirPattern, MirStmt, MirType,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// Emission state for one function body.
pub(super) struct FnEmitter<'a> {
    pub mir: &'a MirModule,
    pub st: &'a mut ModState,
    f: &'a MirFunction,
    allocas: String,
    code: String,
    next_tmp: u32,
    next_label: u32,
    pub cur: String,
    pub locals: BTreeMap<String, (String, MirType)>,
    sret: Option<String>,
    dec_mark: Option<String>,
    trap_blocks: BTreeMap<u8, String>,
    pub terminated: bool,
    /// Innermost-last `(break target, continue target)` labels of enclosing loops.
    pub loop_stack: Vec<(String, String)>,
}

// @sace-calls callable_symbol
// @sace-calls body_slices_arrays
/// Emit `define ... { ... }` for one `SAL-MIR` function.
pub(super) fn emit_function(mir: &MirModule, st: &mut ModState, f: &MirFunction) -> Result<String, LlvmError> {
    let mut e = FnEmitter {
        mir,
        st,
        f,
        allocas: String::new(),
        code: String::new(),
        next_tmp: 0,
        next_label: 0,
        cur: "entry".to_string(),
        locals: BTreeMap::new(),
        sret: f.ret.is_aggregate().then(|| "%sret".to_string()),
        dec_mark: None,
        trap_blocks: BTreeMap::new(),
        terminated: false,
        loop_stack: Vec::new(),
    };
    for (idx, p) in f.params.iter().enumerate() {
        let incoming = format!("%p{idx}");
        if by_pointer(p) {
            if p.mode == ParamMode::Take {
                let slot = e.alloca(&p.ty);
                e.memcpy(&slot, &incoming, mir.size_of(&p.ty));
                e.locals.insert(p.name.clone(), (slot, p.ty.clone()));
            } else {
                e.locals.insert(p.name.clone(), (incoming, p.ty.clone()));
            }
        } else {
            let slot = e.alloca(&p.ty);
            e.store(&p.ty, &incoming, &slot);
            e.locals.insert(p.name.clone(), (slot, p.ty.clone()));
        }
    }
    if f.dec_frame != MirDecFrame::Skip {
        e.dec_mark = Some(e.rt_call("i64", "sal_rt_dec_mark", &[]));
    }
    e.stmts(&f.body)?;
    if !e.terminated {
        e.emit_return(None)?;
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "define {} {}({}) #0 {{\nentry:",
        ret_sig_llvm(&f.ret, false),
        global(&callable_symbol(&f.name, false)),
        param_list(mir, &f.params, &f.ret, true, sal_mir::mir::body_slices_arrays(&f.body))
    );
    out.push_str(&e.allocas);
    out.push_str(&e.code);
    for (code, label) in &e.trap_blocks {
        let _ = writeln!(out, "{label}:\n  call void @.sal.trap(i32 {code})\n  unreachable");
    }
    out.push_str("}\n");
    Ok(out)
}

impl FnEmitter<'_> {
    pub fn err<T>(&self, msg: impl Into<String>) -> Result<T, LlvmError> {
        Err(LlvmError::Emit { function: self.f.name.clone(), message: msg.into() })
    }

    /// Append one instruction line.
    pub fn emit(&mut self, line: &str) {
        let _ = writeln!(self.code, "  {line}");
    }

    /// Append `%tN = <rhs>` and return `%tN`.
    pub fn assign(&mut self, rhs: &str) -> String {
        self.next_tmp += 1;
        let name = format!("%t{}", self.next_tmp);
        let _ = writeln!(self.code, "  {name} = {rhs}");
        name
    }

    pub fn label(&mut self, hint: &str) -> String {
        self.next_label += 1;
        format!("{hint}{}", self.next_label)
    }

    pub fn start_block(&mut self, label: &str) {
        let _ = writeln!(self.code, "{label}:");
        self.cur = label.to_string();
        self.terminated = false;
    }

    /// Entry-block stack slot for a local of type `ty`.
    pub fn alloca(&mut self, ty: &MirType) -> String {
        self.next_tmp += 1;
        let name = format!("%t{}", self.next_tmp);
        let slot = if ty.is_aggregate() { format!("[{} x i8]", self.mir.size_of(ty)) } else { llvm_ty(ty).to_string() };
        let _ = writeln!(self.allocas, "  {name} = alloca {slot}, align 8");
        name
    }

    pub fn store(&mut self, ty: &MirType, value: &str, addr: &str) {
        let line = format!("store {} {value}, ptr {addr}, align {}", llvm_ty(ty), scalar_bytes(ty));
        self.emit(&line);
    }

    pub fn load(&mut self, ty: &MirType, addr: &str) -> String {
        self.assign(&format!("load {}, ptr {addr}, align {}", llvm_ty(ty), scalar_bytes(ty)))
    }

    /// Branch to the shared `@.sal.trap(code)` block when the `i1` value `cond` is true.
    pub fn trap_if(&mut self, cond: &str, code: u8) {
        let next = self.label("trap_label");
        let trap = self.trap_blocks.entry(code).or_insert(next).clone();
        let ok = self.label("ok");
        self.emit(&format!("br i1 {cond}, label %{trap}, label %{ok}"));
        self.start_block(&ok);
    }

    /// Call a C-ABI symbol, declaring it on first use; returns the result (`0` for `void`).
    pub fn rt_call(&mut self, ret: &str, symbol: &str, args: &[(&str, String)]) -> String {
        let tys: Vec<&str> = args.iter().map(|(t, _)| *t).collect();
        self.st.declare(symbol, ret, &tys.join(", "));
        let vals: Vec<String> = args.iter().map(|(t, v)| format!("{t} {v}")).collect();
        let call = format!("call {ret} {}({})", global(symbol), vals.join(", "));
        if ret == "void" {
            self.emit(&call);
            return "0".to_string();
        }
        self.assign(&call)
    }

    // @sace-calls stmt
    pub fn stmts(&mut self, stmts: &[MirStmt]) -> Result<(), LlvmError> {
        for stmt in stmts {
            if self.terminated {
                break;
            }
            self.stmt(stmt)?;
        }
        Ok(())
    }

    // @sace-calls emit_loop_exit
    // @sace-calls emit_match
    // @sace-calls store_value
    // @sace-calls emit_if
    // @sace-calls emit_while
    // @sace-calls emit_for_range
    // @sace-calls emit_array_set
    // @sace-calls emit_drop
    fn stmt(&mut self, stmt: &MirStmt) -> Result<(), LlvmError> {
        match stmt {
            MirStmt::Let { name, ty, value } => {
                let slot = self.alloca(ty);
                self.store_value(ty, value, &slot)?;
                self.locals.insert(name.clone(), (slot, ty.clone()));
            }
            MirStmt::Assign { place, value } => {
                let (addr, ty) = self.place_addr(place)?;
                if ty.is_aggregate() {
                    let tmp = self.alloca(&ty);
                    self.agg_into(value, &tmp)?;
                    self.memcpy(&addr, &tmp, self.mir.size_of(&ty));
                } else {
                    let v = self.scalar(value)?;
                    self.store(&ty, &v, &addr);
                }
            }
            MirStmt::If { cond, then_body, else_body } => self.emit_if(cond, then_body, else_body)?,
            MirStmt::While { cond, body } => self.emit_while(cond, body)?,
            MirStmt::ForRange { var, ty, start, end, body } => self.emit_for_range(var, ty, start, end, body)?,
            MirStmt::Break => self.emit_loop_exit(true)?,
            MirStmt::Continue => self.emit_loop_exit(false)?,
            MirStmt::ArraySet { place, index, value } => self.emit_array_set(place, index, value)?,
            MirStmt::Match { scrutinee, arms } => self.emit_match(scrutinee, arms)?,
            MirStmt::TrapIf { cond, code } => {
                let c = self.cond_i1(cond)?;
                self.trap_if(&c, *code);
            }
            MirStmt::Return(value) => self.emit_return(value.as_ref())?,
            MirStmt::Expr(e) if e.ty.is_aggregate() => {
                let tmp = self.alloca(&e.ty);
                self.agg_into(e, &tmp)?;
            }
            MirStmt::Expr(e) => {
                self.scalar(e)?;
            }
            MirStmt::Drop(place) => self.emit_drop(place)?,
        }
        Ok(())
    }

    /// Emit `body` in block `label`, falling through to `next`; returns `true` if it terminated.
    pub fn branch(&mut self, label: &str, body: &[MirStmt], next: &str) -> Result<bool, LlvmError> {
        self.start_block(label);
        self.stmts(body)?;
        let term = self.terminated;
        if !term {
            self.emit(&format!("br label %{next}"));
        }
        Ok(term)
    }

    pub fn store_value(&mut self, ty: &MirType, value: &MirExpr, addr: &str) -> Result<(), LlvmError> {
        if ty.is_aggregate() {
            return self.agg_into(value, addr);
        }
        let v = self.scalar(value)?;
        self.store(ty, &v, addr);
        Ok(())
    }

    fn emit_match(&mut self, scrutinee: &MirExpr, arms: &[MirArm]) -> Result<(), LlvmError> {
        let (disc, disc_ty, base) = if scrutinee.ty.is_aggregate() {
            let base = self.agg_ptr(scrutinee)?;
            (self.load(&MirType::Int(sal_core::numeric::IntWidth::Int64), &base), "i64", Some(base))
        } else {
            (self.scalar(scrutinee)?, llvm_ty(&scrutinee.ty), None)
        };
        let merge = self.label("endmatch");
        let mut falls = false;
        let mut wildcard = false;
        for arm in arms {
            let expected = match &arm.pattern {
                MirPattern::Wildcard => {
                    wildcard = true;
                    let arm_l = self.label("arm");
                    self.emit(&format!("br label %{arm_l}"));
                    falls |= !self.branch(&arm_l, &arm.body, &merge)?;
                    break;
                }
                MirPattern::Variant { tag, .. } => i128::from(*tag),
                MirPattern::Int(n) => *n,
                MirPattern::Bool(b) => i128::from(*b),
            };
            let k = super::expr::int_const(expected, &scrutinee.ty);
            let c = self.assign(&format!("icmp eq {disc_ty} {disc}, {k}"));
            let (arm_l, next) = (self.label("arm"), self.label("next"));
            self.emit(&format!("br i1 {c}, label %{arm_l}, label %{next}"));
            self.start_block(&arm_l);
            if let (MirPattern::Variant { tag, bindings, .. }, Some(base), MirType::Choice(choice)) =
                (&arm.pattern, &base, &scrutinee.ty)
            {
                let mir = self.mir;
                let variant = mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == *tag));
                for b in bindings {
                    let Some(field) = variant.and_then(|v| v.fields.iter().find(|f| f.name == b.field)) else {
                        return self.err(format!("unknown payload field `{}`", b.field));
                    };
                    let src = self.gep(base, field.offset);
                    let slot = self.alloca(&b.ty);
                    self.copy_value(&b.ty, &src, &slot);
                    self.locals.insert(b.local.clone(), (slot, b.ty.clone()));
                }
            }
            self.stmts(&arm.body)?;
            if !self.terminated {
                self.emit(&format!("br label %{merge}"));
                falls = true;
            }
            self.start_block(&next);
        }
        if !wildcard {
            self.emit(&format!("br label %{merge}"));
            falls = true;
        }
        if falls {
            self.start_block(&merge);
        } else {
            self.terminated = true;
        }
        Ok(())
    }

    /// Copy one value of type `ty` from address `src` to address `dst`.
    pub fn copy_value(&mut self, ty: &MirType, src: &str, dst: &str) {
        if ty.is_aggregate() {
            self.memcpy(dst, src, self.mir.size_of(ty));
        } else {
            let v = self.load(ty, src);
            self.store(ty, &v, dst);
        }
    }

    // @sace-calls keep_decimals
    pub fn emit_return(&mut self, value: Option<&MirExpr>) -> Result<(), LlvmError> {
        let f = self.f;
        let ret_val = if f.ret.is_aggregate() {
            if let (Some(v), Some(sret)) = (value, self.sret.clone()) {
                self.agg_into(v, &sret)?;
            }
            "0".to_string()
        } else {
            match value {
                Some(v) => self.scalar(v)?,
                None => super::expr::zero_const(&f.ret).to_string(),
            }
        };
        if let Some(mark) = self.dec_mark.clone() {
            for name in &f.keep_decimals {
                if let Some((addr, ty)) = self.locals.get(name).cloned() {
                    self.keep_decimals(&addr, &ty);
                }
            }
            if let (Some(_), Some(sret)) = (value, self.sret.clone()) {
                self.keep_decimals(&sret, &f.ret);
            }
            let keep = if f.dec_frame == MirDecFrame::KeepReturn && value.is_some() { ret_val.clone() } else { "-1".to_string() };
            self.rt_call("i64", "sal_rt_dec_release_from", &[("i64", mark), ("i64", keep)]);
        }
        self.emit(&format!("ret {} {ret_val}", ret_llvm(&f.ret, false)));
        self.terminated = true;
        Ok(())
    }

    /// Mark every `Decimal128` handle stored at `addr` (of type `ty`) as surviving this frame.
    // @sace-calls keep_array_decimals
    // @sace-calls contains_decimal
    pub fn keep_decimals(&mut self, addr: &str, ty: &MirType) {
        let mir = self.mir;
        match ty {
            MirType::Array(elem, len) if mir.contains_decimal(elem) => self.keep_array_decimals(addr, elem, *len),
            MirType::Decimal => {
                let h = self.load(ty, addr);
                self.rt_call("i64", "sal_rt_dec_keep", &[("i64", h)]);
            }
            MirType::Record(n) => {
                for field in mir.records.get(n).into_iter().flat_map(|r| &r.fields) {
                    if mir.contains_decimal(&field.ty) {
                        let at = self.gep(addr, field.offset);
                        self.keep_decimals(&at, &field.ty);
                    }
                }
            }
            MirType::Choice(n) => {
                let variants = mir.choices.get(n).into_iter().flat_map(|c| &c.variants);
                let with_dec: Vec<_> = variants.filter(|v| v.fields.iter().any(|f| mir.contains_decimal(&f.ty))).collect();
                if with_dec.is_empty() {
                    return;
                }
                let tag = self.load(&MirType::Int(sal_core::numeric::IntWidth::Int64), addr);
                for v in with_dec {
                    let c = self.assign(&format!("icmp eq i64 {tag}, {}", v.tag));
                    let (keep_l, next) = (self.label("keep"), self.label("kept"));
                    self.emit(&format!("br i1 {c}, label %{keep_l}, label %{next}"));
                    self.start_block(&keep_l);
                    for field in v.fields.iter().filter(|f| mir.contains_decimal(&f.ty)) {
                        let at = self.gep(addr, field.offset);
                        self.keep_decimals(&at, &field.ty);
                    }
                    self.emit(&format!("br label %{next}"));
                    self.start_block(&next);
                }
            }
            _ => {}
        }
    }
}
