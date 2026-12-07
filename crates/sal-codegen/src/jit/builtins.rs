use super::JitError;
use super::numeric::{ClifScalar, widen_int_to_i64};
use cranelift_codegen::ir::{AbiParam, InstBuilder, Type, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_jit::JITModule;
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module as ClifModule};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy)]
pub struct BuiltinSpec {
    pub symbol: &'static str,
    pub arity: usize,
}

pub fn lookup_builtin(name: &str) -> Option<BuiltinSpec> {
    let (symbol, arity) = match name {
        "listNew" => ("sal_rt_list_new", 0),
        "listClone" => ("sal_rt_list_clone", 1),
        "listDrop" => ("sal_rt_list_drop", 1),
        "listRefCount" => ("sal_rt_list_rc", 1),
        "listPush" => ("sal_rt_list_push", 2),
        "listLength" => ("sal_rt_list_len", 1),
        "listGet" => ("sal_rt_list_get", 2),
        "listSet" => ("sal_rt_list_set", 3),
        "poolNew" => ("sal_rt_pool_new", 0),
        "poolNewBounded" => ("sal_rt_pool_new_bounded", 1),
        "poolAlloc" => ("sal_rt_pool_alloc", 2),
        "poolGet" => ("sal_rt_pool_get", 2),
        "poolSet" => ("sal_rt_pool_set", 3),
        "poolFree" => ("sal_rt_pool_free", 2),
        "poolIsLive" => ("sal_rt_pool_is_live", 2),
        "poolLength" => ("sal_rt_pool_len", 1),
        "poolCapacity" => ("sal_rt_pool_capacity", 1),
        "mapNew" => ("sal_rt_map_new", 0),
        "mapClone" => ("sal_rt_map_clone", 1),
        "mapDrop" => ("sal_rt_map_drop", 1),
        "mapRefCount" => ("sal_rt_map_rc", 1),
        "mapSet" => ("sal_rt_map_set", 3),
        "mapGet" => ("sal_rt_map_get", 2),
        "mapHas" => ("sal_rt_map_has", 2),
        "mapLength" => ("sal_rt_map_len", 1),
        "stringLength" => ("sal_rt_str_len", 1),
        "stringByteAt" => ("sal_rt_str_byte_at", 2),
        "stringSlice" => ("sal_rt_str_slice", 3),
        "stringConcat" => ("sal_rt_str_concat", 2),
        "stringEquals" => ("sal_rt_str_eq", 2),
        "bytesNew" => ("sal_rt_bytes_new", 0),
        "bytesLength" => ("sal_rt_bytes_len", 1),
        "bytesPush" => ("sal_rt_bytes_push", 2),
        "bytesGet" => ("sal_rt_bytes_get", 2),
        "bytesSet" => ("sal_rt_bytes_set", 3),
        "decimalFromInt" => ("sal_rt_dec_from_int", 1),
        "decimalFromScaled" => ("sal_rt_dec_from_scaled", 2),
        "decimalAdd" => ("sal_rt_dec_add", 2),
        "decimalSub" => ("sal_rt_dec_sub", 2),
        "decimalMul" => ("sal_rt_dec_mul", 2),
        "decimalEquals" => ("sal_rt_dec_eq", 2),
        "decimalLessThan" => ("sal_rt_dec_lt", 2),
        "decimalMantissa" => ("sal_rt_dec_mantissa", 1),
        "decimalScale" => ("sal_rt_dec_scale", 1),
        "printInt" => ("sal_rt_io_print_i64", 1),
        "printText" => ("sal_rt_io_print_str", 1),
        _ => return None,
    };
    Some(BuiltinSpec { symbol, arity })
}

pub struct BuiltinCache {
    imports: BTreeMap<&'static str, FuncId>,
    str_data: BTreeMap<String, DataId>,
}

fn import_rt_sig(
    cache: &mut BuiltinCache,
    jit_module: &mut JITModule,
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

fn lower_bytes_lit_call(
    cache: &mut BuiltinCache,
    fn_name: &str,
    symbol: &'static str,
    text: &str,
    ptr_ty: Type,
    builder: &mut FunctionBuilder<'_>,
    jit_module: &mut JITModule,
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
                .declare_data(&data_name, Linkage::Preemptible, false, false)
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
    pub fn new() -> Self {
        Self {
            imports: BTreeMap::new(),
            str_data: BTreeMap::new(),
        }
    }

    pub fn call_rt_i64(
        &mut self,
        fn_name: &str,
        symbol: &'static str,
        arg_vals: &[Value],
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut JITModule,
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

    pub fn call_rt_f64_to_i64(
        &mut self,
        fn_name: &str,
        symbol: &'static str,
        val: Value,
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut JITModule,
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

    pub fn call_rt_i64_to_f64(
        &mut self,
        fn_name: &str,
        symbol: &'static str,
        val: Value,
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut JITModule,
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

    pub(crate) fn lower_builtin_call(
        &mut self,
        fn_name: &str,
        callee: &str,
        spec: BuiltinSpec,
        args: &[(Value, ClifScalar)],
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut JITModule,
    ) -> Result<Value, JitError> {
        if args.len() != spec.arity {
            return Err(JitError::Lower {
                function: fn_name.to_string(),
                message: format!(
                    "builtin `{callee}` expects {} arg(s), got {}",
                    spec.arity,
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
        self.call_rt_i64(fn_name, spec.symbol, &i64_args, builder, jit_module)
    }

    pub fn lower_str_lit(
        &mut self,
        fn_name: &str,
        text: &str,
        ptr_ty: Type,
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut JITModule,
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

    pub fn lower_dec_lit(
        &mut self,
        fn_name: &str,
        raw: &str,
        ptr_ty: Type,
        builder: &mut FunctionBuilder<'_>,
        jit_module: &mut JITModule,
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
