//! Exact `Decimal128` runtime import cache, literals, arithmetic, casts, and trap checks for AOT.

use super::AotError;
use super::lower::ObjectFnLowerer;
use crate::jit::checked::TrapSink;
use crate::jit::checked_cast::emit_checked_int_cast;
use crate::jit::{ClifScalar, widen_int_to_i64};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, TrapCode, Type, Value, types};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module as ClifModule};
use cranelift_object::ObjectModule;
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

pub struct AotRuntimeImports {
    funcs: BTreeMap<&'static str, FuncId>,
    str_data: BTreeMap<String, DataId>,
}

impl AotRuntimeImports {
    pub fn new() -> Self {
        Self {
            funcs: BTreeMap::new(),
            str_data: BTreeMap::new(),
        }
    }

    pub fn import_sig(
        &mut self,
        obj_mod: &mut ObjectModule,
        symbol: &'static str,
        params: &[Type],
        ret: Type,
    ) -> Result<FuncId, AotError> {
        if let Some(&id) = self.funcs.get(symbol) {
            return Ok(id);
        }
        let mut sig = obj_mod.make_signature();
        for &ty in params {
            sig.params.push(AbiParam::new(ty));
        }
        sig.returns.push(AbiParam::new(ret));
        let id = obj_mod
            .declare_function(symbol, Linkage::Import, &sig)
            .map_err(|e| AotError::Module(format!("import `{symbol}`: {e}")))?;
        self.funcs.insert(symbol, id);
        Ok(id)
    }

    pub fn intern_bytes(
        &mut self,
        obj_mod: &mut ObjectModule,
        text: &str,
    ) -> Result<DataId, AotError> {
        if let Some(&id) = self.str_data.get(text) {
            return Ok(id);
        }
        let data_name = format!("__sal_aot_lit_{}", self.str_data.len());
        let data_id = obj_mod
            .declare_data(&data_name, Linkage::Local, false, false)
            .map_err(|e| AotError::Module(format!("declare data `{data_name}`: {e}")))?;
        let mut desc = DataDescription::new();
        desc.define(text.as_bytes().to_vec().into_boxed_slice());
        obj_mod
            .define_data(data_id, &desc)
            .map_err(|e| AotError::Module(format!("define data `{data_name}`: {e}")))?;
        self.str_data.insert(text.to_string(), data_id);
        Ok(data_id)
    }
}

impl<'a, 'b, 'c> ObjectFnLowerer<'a, 'b, 'c> {
    pub fn call_rt_i64(
        &mut self,
        symbol: &'static str,
        args: &[Value],
    ) -> Result<Value, AotError> {
        let param_tys = vec![types::I64; args.len()];
        let func_id = self
            .rt_imports
            .import_sig(self.obj_mod, symbol, &param_tys, types::I64)?;
        let func_ref = self.obj_mod.declare_func_in_func(func_id, self.builder.func);
        let call = self.builder.ins().call(func_ref, args);
        self.builder
            .inst_results(call)
            .first()
            .copied()
            .ok_or_else(|| AotError::Lower {
                function: self.fn_name.to_string(),
                message: format!("runtime `{symbol}` returned no value"),
            })
    }

    pub fn call_rt_f64_to_i64(
        &mut self,
        symbol: &'static str,
        val: Value,
    ) -> Result<Value, AotError> {
        let func_id =
            self.rt_imports
                .import_sig(self.obj_mod, symbol, &[types::F64], types::I64)?;
        let func_ref = self.obj_mod.declare_func_in_func(func_id, self.builder.func);
        let call = self.builder.ins().call(func_ref, &[val]);
        self.builder
            .inst_results(call)
            .first()
            .copied()
            .ok_or_else(|| AotError::Lower {
                function: self.fn_name.to_string(),
                message: format!("runtime `{symbol}` returned no value"),
            })
    }

    pub fn call_rt_i64_to_f64(
        &mut self,
        symbol: &'static str,
        val: Value,
    ) -> Result<Value, AotError> {
        let func_id =
            self.rt_imports
                .import_sig(self.obj_mod, symbol, &[types::I64], types::F64)?;
        let func_ref = self.obj_mod.declare_func_in_func(func_id, self.builder.func);
        let call = self.builder.ins().call(func_ref, &[val]);
        self.builder
            .inst_results(call)
            .first()
            .copied()
            .ok_or_else(|| AotError::Lower {
                function: self.fn_name.to_string(),
                message: format!("runtime `{symbol}` returned no value"),
            })
    }

    pub fn emit_bytes_lit_call(
        &mut self,
        symbol: &'static str,
        text: &str,
    ) -> Result<Value, AotError> {
        let len_i64 = i64::try_from(text.len()).map_err(|_| AotError::Lower {
            function: self.fn_name.to_string(),
            message: "literal exceeds i64 byte length".to_string(),
        })?;
        let ptr_ty = self.ctx.ptr_ty;
        let ptr_val = if text.is_empty() {
            self.builder.ins().iconst(ptr_ty, 0)
        } else {
            let data_id = self.rt_imports.intern_bytes(self.obj_mod, text)?;
            let gv = self.obj_mod.declare_data_in_func(data_id, self.builder.func);
            self.builder.ins().symbol_value(ptr_ty, gv)
        };
        let len_val = self.builder.ins().iconst(types::I64, len_i64);
        let func_id = self.rt_imports.import_sig(
            self.obj_mod,
            symbol,
            &[ptr_ty, types::I64],
            types::I64,
        )?;
        let func_ref = self.obj_mod.declare_func_in_func(func_id, self.builder.func);
        let call = self.builder.ins().call(func_ref, &[ptr_val, len_val]);
        self.builder
            .inst_results(call)
            .first()
            .copied()
            .ok_or_else(|| AotError::Lower {
                function: self.fn_name.to_string(),
                message: format!("runtime `{symbol}` returned no handle"),
            })
    }

    pub fn trap_if_arith_error(&mut self) -> Result<(), AotError> {
        let had = self.call_rt_i64("sal_rt_has_arith_error", &[])?;
        let cond = self.builder.ins().icmp_imm_s(IntCC::NotEqual, had, 0);
        let mut trap = TrapSink::Aot;
        trap.emit_trap_if(self.builder, cond, TrapCode::INTEGER_OVERFLOW)
            .map_err(|message| AotError::Lower {
                function: self.fn_name.to_string(),
                message,
            })
    }

    pub fn emit_dec_int_lit(&mut self, val: i128) -> Result<(Value, ClifScalar), AotError> {
        let h = if let Ok(v64) = i64::try_from(val) {
            let arg = self.builder.ins().iconst(types::I64, v64);
            self.call_rt_i64("sal_rt_dec_from_int", &[arg])?
        } else {
            let raw = val.to_string();
            self.emit_bytes_lit_call("sal_rt_dec_from_str", &raw)?
        };
        self.trap_if_arith_error()?;
        Ok((h, ClifScalar::Decimal))
    }

    pub fn emit_dec_str_lit(&mut self, raw: &str) -> Result<(Value, ClifScalar), AotError> {
        let h = self.emit_bytes_lit_call("sal_rt_dec_from_str", raw)?;
        self.trap_if_arith_error()?;
        Ok((h, ClifScalar::Decimal))
    }

    pub fn emit_dec_binop(
        &mut self,
        op: BinOp,
        l: Value,
        r: Value,
    ) -> Result<(Value, ClifScalar), AotError> {
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let sym = match op {
                    BinOp::Add => "sal_rt_dec_add",
                    BinOp::Sub => "sal_rt_dec_sub",
                    _ => "sal_rt_dec_mul",
                };
                let out = self.call_rt_i64(sym, &[l, r])?;
                self.trap_if_arith_error()?;
                Ok((out, ClifScalar::Decimal))
            }
            BinOp::Eq => Ok((self.call_rt_i64("sal_rt_dec_eq", &[l, r])?, ClifScalar::Bool)),
            BinOp::Ne => {
                let eq = self.call_rt_i64("sal_rt_dec_eq", &[l, r])?;
                let ne = self.builder.ins().icmp_imm_s(IntCC::Equal, eq, 0);
                Ok((self.builder.ins().uextend(types::I64, ne), ClifScalar::Bool))
            }
            BinOp::Lt => Ok((self.call_rt_i64("sal_rt_dec_lt", &[l, r])?, ClifScalar::Bool)),
            BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let cmp = self.call_rt_i64("sal_rt_dec_cmp", &[l, r])?;
                let flag = match op {
                    BinOp::Gt => self.builder.ins().icmp_imm_s(IntCC::Equal, cmp, 1),
                    BinOp::Ge => {
                        self.builder
                            .ins()
                            .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, cmp, 0)
                    }
                    _ => {
                        let is_lt = self.builder.ins().icmp_imm_s(IntCC::Equal, cmp, -1);
                        let is_eq = self.builder.ins().icmp_imm_s(IntCC::Equal, cmp, 0);
                        self.builder.ins().bor(is_lt, is_eq)
                    }
                };
                Ok((self.builder.ins().uextend(types::I64, flag), ClifScalar::Bool))
            }
            _ => self.fail(format!("operator `{op}` is unsupported on Decimal")),
        }
    }

    pub fn emit_dec_cast(
        &mut self,
        val: Value,
        src: ClifScalar,
        dst: ClifScalar,
    ) -> Result<Value, AotError> {
        match (src, dst) {
            (ClifScalar::Int(IntWidth::UInt64), ClifScalar::Decimal) => {
                let h = self.call_rt_i64("sal_rt_dec_from_u64", &[val])?;
                self.trap_if_arith_error()?;
                Ok(h)
            }
            (ClifScalar::Int(_), ClifScalar::Decimal) => {
                let wide = widen_int_to_i64(self.builder, val, src);
                let h = self.call_rt_i64("sal_rt_dec_from_int", &[wide])?;
                self.trap_if_arith_error()?;
                Ok(h)
            }
            (ClifScalar::Decimal, ClifScalar::Int(dw)) => {
                let (sym, src_w) = if dw.is_signed() {
                    ("sal_rt_dec_to_int", IntWidth::Int64)
                } else {
                    ("sal_rt_dec_to_u64", IntWidth::UInt64)
                };
                let raw = self.call_rt_i64(sym, &[val])?;
                self.trap_if_arith_error()?;
                let mut trap = TrapSink::Aot;
                emit_checked_int_cast(self.builder, raw, src_w, dw, &mut trap).map_err(|message| {
                    AotError::Lower {
                        function: self.fn_name.to_string(),
                        message,
                    }
                })
            }
            (ClifScalar::F32 | ClifScalar::F64, ClifScalar::Decimal) => {
                let f64_val = if src == ClifScalar::F32 {
                    self.builder.ins().fpromote(types::F64, val)
                } else {
                    val
                };
                let h = self.call_rt_f64_to_i64("sal_rt_dec_from_f64", f64_val)?;
                self.trap_if_arith_error()?;
                Ok(h)
            }
            (ClifScalar::Decimal, ClifScalar::F32 | ClifScalar::F64) => {
                let f64_val = self.call_rt_i64_to_f64("sal_rt_dec_to_f64", val)?;
                Ok(if dst == ClifScalar::F32 {
                    self.builder.ins().fdemote(types::F32, f64_val)
                } else {
                    f64_val
                })
            }
            _ => self.fail(format!("unsupported cast from {src:?} to {dst:?}")),
        }
    }
}
