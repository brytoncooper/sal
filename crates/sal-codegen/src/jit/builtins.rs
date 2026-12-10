use super::JitError;
use super::numeric::{ClifScalar, widen_int_to_i64};
use cranelift_codegen::ir::{AbiParam, InstBuilder, Type, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module as ClifModule};
use std::collections::BTreeMap;

use sal_core::builtins::BuiltinSpec;

pub struct BuiltinCache {
    imports: BTreeMap<&'static str, FuncId>,
    str_data: BTreeMap<String, DataId>,
    data_linkage: Linkage,
}

fn import_rt_sig<M: ClifModule>(
    cache: &mut BuiltinCache,
    jit_module: &mut M,
    symbol: &'static str,
    params: &[Type],
    ret: Type,
) -> Result<FuncId, JitError> {
    if let Some(&id) = cache.imports.get(symbol) {
        return Ok(id);
    }
    let mut sig = jit_module.make_signature();
    for &ty in params {
        sig.params.push(AbiParam::new(ty));
    }
    sig.returns.push(AbiParam::new(ret));
    let id = jit_module
        .declare_function(symbol, Linkage::Import, &sig)
        .map_err(|e| JitError::Module(format!("import `{symbol}`: {e}")))?;
    cache.imports.insert(symbol, id);
    Ok(id)
}

fn lower_bytes_lit_call<M: ClifModule>(
    cache: &mut BuiltinCache,
    fn_name: &str,
    symbol: &'static str,
    text: &str,
    ptr_ty: Type,
    builder: &mut FunctionBuilder<'_>,
    jit_module: &mut M,
) -> Result<Value, JitError> {
    let len_i64 = i64::try_from(text.len()).map_err(|_| JitError::Lower {
        function: fn_name.to_string(),
        message: "literal exceeds i64 byte length".to_string(),
    })?;
    let ptr_val = if text.is_empty() {
        builder.ins().iconst(ptr_ty, 0)
    } else {
        let data_id = if let Some(&id) = cache.str_data.get(text) {
            id
        } else {
            let data_name = format!("__sal_str_{}", cache.str_data.len());
            let data_id = jit_module
                .declare_data(&data_name, cache.data_linkage, false, false)
                .map_err(|e| JitError::Module(format!("declare data `{data_name}`: {e}")))?;
            let mut desc = DataDescription::new();
            desc.define(text.as_bytes().to_vec().into_boxed_slice());
            jit_module
                .define_data(data_id, &desc)
                .map_err(|e| JitError::Module(format!("define data `{data_name}`: {e}")))?;
            cache.str_data.insert(text.to_string(), data_id);
            data_id
        };
        let gv = jit_module.declare_data_in_func(data_id, builder.func);
        builder.ins().symbol_value(ptr_ty, gv)
    };
    let len_val = builder.ins().iconst(types::I64, len_i64);
    let func_id = import_rt_sig(cache, jit_module, symbol, &[ptr_ty, types::I64], types::I64)?;
    let func_ref = jit_module.declare_func_in_func(func_id, builder.func);
    let call = builder.ins().call(func_ref, &[ptr_val, len_val]);
    builder
        .inst_results(call)
        .first()
        .copied()
        .ok_or_else(|| JitError::Lower {
            function: fn_name.to_string(),
            message: format!("{symbol} returned no handle"),
        })
}

impl BuiltinCache {
    pub fn new(data_linkage: Linkage) -> Self {
        Self {
            imports: BTreeMap::new(),
            str_data: BTreeMap::new(),
            data_linkage,
        }
    }

    pub fn call_rt_i64<M: ClifModule>(
        &mut self,
        fn_name: &str,
        symbol: &'static str,
        arg_vals: &[Value],
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut M,
    ) -> Result<Value, JitError> {
        let param_tys = vec![types::I64; arg_vals.len()];
        let func_id = import_rt_sig(self, jit_module, symbol, &param_tys, types::I64)?;
        let func_ref = jit_module.declare_func_in_func(func_id, builder.func);
        let call = builder.ins().call(func_ref, arg_vals);
        builder
            .inst_results(call)
            .first()
            .copied()
            .ok_or_else(|| JitError::Lower {
                function: fn_name.to_string(),
                message: format!("runtime `{symbol}` returned no value"),
            })
    }

    pub fn call_rt_f64_to_i64<M: ClifModule>(
        &mut self,
        fn_name: &str,
        symbol: &'static str,
        val: Value,
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut M,
    ) -> Result<Value, JitError> {
        let func_id = import_rt_sig(self, jit_module, symbol, &[types::F64], types::I64)?;
        let func_ref = jit_module.declare_func_in_func(func_id, builder.func);
        let call = builder.ins().call(func_ref, &[val]);
        builder
            .inst_results(call)
            .first()
            .copied()
            .ok_or_else(|| JitError::Lower {
                function: fn_name.to_string(),
                message: format!("runtime `{symbol}` returned no value"),
            })
    }

    pub fn call_rt_i64_to_f64<M: ClifModule>(
        &mut self,
        fn_name: &str,
        symbol: &'static str,
        val: Value,
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut M,
    ) -> Result<Value, JitError> {
        let func_id = import_rt_sig(self, jit_module, symbol, &[types::I64], types::F64)?;
        let func_ref = jit_module.declare_func_in_func(func_id, builder.func);
        let call = builder.ins().call(func_ref, &[val]);
        builder
            .inst_results(call)
            .first()
            .copied()
            .ok_or_else(|| JitError::Lower {
                function: fn_name.to_string(),
                message: format!("runtime `{symbol}` returned no value"),
            })
    }

    pub(crate) fn lower_builtin_call<M: ClifModule>(
        &mut self,
        fn_name: &str,
        callee: &str,
        spec: BuiltinSpec,
        args: &[(Value, ClifScalar)],
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut M,
    ) -> Result<Value, JitError> {
        if args.len() != spec.arity() {
            return Err(JitError::Lower {
                function: fn_name.to_string(),
                message: format!(
                    "builtin `{callee}` expects {} arg(s), got {}",
                    spec.arity(),
                    args.len()
                ),
            });
        }
        let mut i64_args = Vec::with_capacity(args.len());
        for (idx, &(val, scalar)) in args.iter().enumerate() {
            let widened = widen_int_to_i64(builder, val, scalar);
            let ty = builder.func.dfg.value_type(widened);
            if ty != types::I64 {
                return Err(JitError::Lower {
                    function: fn_name.to_string(),
                    message: format!("builtin `{callee}` arg {idx} expects Int/handle, got {ty}"),
                });
            }
            i64_args.push(widened);
        }
        self.call_rt_i64(fn_name, spec.rt_symbol, &i64_args, builder, jit_module)
    }

    pub fn lower_str_lit<M: ClifModule>(
        &mut self,
        fn_name: &str,
        text: &str,
        ptr_ty: Type,
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut M,
    ) -> Result<Value, JitError> {
        lower_bytes_lit_call(
            self,
            fn_name,
            "sal_rt_str_from_utf8",
            text,
            ptr_ty,
            builder,
            jit_module,
        )
    }

    pub fn lower_dec_lit<M: ClifModule>(
        &mut self,
        fn_name: &str,
        raw: &str,
        ptr_ty: Type,
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut M,
    ) -> Result<Value, JitError> {
        lower_bytes_lit_call(
            self,
            fn_name,
            "sal_rt_dec_from_str",
            raw,
            ptr_ty,
            builder,
            jit_module,
        )
    }
}
