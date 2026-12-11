pub(crate) mod builtins;
mod calls;
pub(crate) mod checked;
pub(crate) mod checked_cast;
pub(crate) mod choice;
pub(crate) mod dec_scope;
mod expr;
pub(crate) mod layout;
pub(crate) mod lower;
mod numeric;

use builtins::BuiltinCache;
use checked::ClifTargetMode;
pub(crate) use choice::ChoiceLayout;
use cranelift_codegen::ir::{AbiParam, Signature, Type, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::FunctionBuilderContext;
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId, Linkage, Module as ClifModule};
use layout::build_aggregate_layouts;
use lower::{LowerEnv, RecordLayout, lower_function};
pub(crate) use numeric::{ClifScalar, clif_type_of, scalar_of_type_expr};
use sal_core::ast::{ChoiceDecl, FnDecl, FnSig, Item, Module, ParamMode, RecordDecl, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum JitError {
    #[error("Cranelift ISA error: {0}")]
    Isa(String),
    #[error("Cranelift module error: {0}")]
    Module(String),
    #[error("lowering error in `{function}`: {message}")]
    Lower { function: String, message: String },
    #[error("runtime arithmetic or trap error in `{name}`: {message}")]
    RuntimeTrap { name: String, message: String },
    #[error("function `{0}` not found in compiled module")]
    FunctionNotFound(String),
    #[error("function `{name}` expects {expected} scalar arg(s), got {actual}")]
    ArityMismatch { name: String, expected: usize, actual: usize },
    #[error("signature mismatch calling `{name}`: {message}")]
    SignatureMismatch { name: String, message: String },
    #[error("unsupported arity {0} for direct scalar call (max 6)")]
    TooManyArgs(usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum JitType {
    Scalar(ClifScalar),
    Record(String),
    Choice(String),
}

struct ExportedFn {
    func_id: FuncId,
    params: Vec<JitType>,
    ret: JitType,
    has_edit_param: bool,
}

pub struct CompiledModule {
    module: JITModule,
    exports: BTreeMap<String, ExportedFn>,
    pub compile_micros: u128,
    pub target_triple: String,
}

macro_rules! invoke_c_scalar {
    ($name:expr, $ptr:expr, $args:expr, $t:ty) => {{
        let top_mark = crate::runtime::sal_rt_dec_mark();
        let val = match $args.len() {
            0 => std::mem::transmute::<*const u8, extern "C" fn() -> $t>($ptr)(),
            1 => std::mem::transmute::<*const u8, extern "C" fn($t) -> $t>($ptr)($args[0]),
            2 => std::mem::transmute::<*const u8, extern "C" fn($t, $t) -> $t>($ptr)($args[0], $args[1]),
            3 => std::mem::transmute::<*const u8, extern "C" fn($t, $t, $t) -> $t>($ptr)($args[0], $args[1], $args[2]),
            4 => std::mem::transmute::<*const u8, extern "C" fn($t, $t, $t, $t) -> $t>($ptr)($args[0], $args[1], $args[2], $args[3]),
            5 => std::mem::transmute::<*const u8, extern "C" fn($t, $t, $t, $t, $t) -> $t>($ptr)($args[0], $args[1], $args[2], $args[3], $args[4]),
            6 => std::mem::transmute::<*const u8, extern "C" fn($t, $t, $t, $t, $t, $t) -> $t>($ptr)($args[0], $args[1], $args[2], $args[3], $args[4], $args[5]),
            n => return Err(JitError::TooManyArgs(n)),
        };
        if crate::runtime::sal_rt_take_arith_error() != 0 {
            let _ = crate::runtime::sal_rt_dec_release_from(top_mark, -1);
            return Err(JitError::RuntimeTrap {
                name: $name.to_string(),
                message: "checked arithmetic, conversion, or division trap".to_string(),
            });
        }
        Ok(val)
    }};
}

impl CompiledModule {
    fn resolve_callable(
        &self,
        name: &str,
        arg_count: usize,
        expected_ty: Type,
    ) -> Result<*const u8, JitError> {
        let exported = self.exports.get(name)
            .ok_or_else(|| JitError::FunctionNotFound(name.to_string()))?;
        if exported.has_edit_param {
            return Err(JitError::SignatureMismatch {
                name: name.to_string(),
                message: "direct scalar call does not support edit parameters".to_string(),
            });
        }
        if arg_count != exported.params.len() {
            return Err(JitError::ArityMismatch {
                name: name.to_string(), expected: exported.params.len(), actual: arg_count,
            });
        }
        if arg_count > 6 {
            return Err(JitError::TooManyArgs(arg_count));
        }
        let matches_ty = |jt: &JitType| match jt {
            JitType::Scalar(s) => clif_type_of(*s) == expected_ty,
            JitType::Record(_) | JitType::Choice(_) => false,
        };
        if !matches_ty(&exported.ret) || !exported.params.iter().all(matches_ty) {
            return Err(JitError::SignatureMismatch {
                name: name.to_string(),
                message: format!("expected all `{expected_ty}` params and return"),
            });
        }
        let _ = crate::runtime::sal_rt_take_arith_error();
        Ok(self.module.get_finalized_function(exported.func_id))
    }

    pub fn call_i64(&self, name: &str, args: &[i64]) -> Result<i64, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I64)?;
        unsafe { invoke_c_scalar!(name, ptr, args, i64) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_u64(&self, name: &str, args: &[u64]) -> Result<u64, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I64)?;
        unsafe { invoke_c_scalar!(name, ptr, args, u64) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_i32(&self, name: &str, args: &[i32]) -> Result<i32, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I32)?;
        unsafe { invoke_c_scalar!(name, ptr, args, i32) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_u32(&self, name: &str, args: &[u32]) -> Result<u32, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I32)?;
        unsafe { invoke_c_scalar!(name, ptr, args, u32) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_i16(&self, name: &str, args: &[i16]) -> Result<i16, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I16)?;
        unsafe { invoke_c_scalar!(name, ptr, args, i16) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_u16(&self, name: &str, args: &[u16]) -> Result<u16, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I16)?;
        unsafe { invoke_c_scalar!(name, ptr, args, u16) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_i8(&self, name: &str, args: &[i8]) -> Result<i8, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I8)?;
        unsafe { invoke_c_scalar!(name, ptr, args, i8) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_u8(&self, name: &str, args: &[u8]) -> Result<u8, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I8)?;
        unsafe { invoke_c_scalar!(name, ptr, args, u8) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_f32(&self, name: &str, args: &[f32]) -> Result<f32, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::F32)?;
        unsafe { invoke_c_scalar!(name, ptr, args, f32) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_f64(&self, name: &str, args: &[f64]) -> Result<f64, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::F64)?;
        unsafe { invoke_c_scalar!(name, ptr, args, f64) } // SAFETY: verified by resolve_callable.
    }
    pub fn function_names(&self) -> Vec<&str> {
        self.exports.keys().map(String::as_str).collect()
    }
}

pub(crate) fn unwrap_unit_type<'a>(
    ty: &'a TypeExpr,
    units: &'a BTreeMap<String, TypeExpr>,
) -> &'a TypeExpr {
    let mut cur = ty;
    for _ in 0..16 {
        match cur {
            TypeExpr::Named(name) => match units.get(name) {
                Some(base) => cur = base,
                None => break,
            },
            TypeExpr::Generic { name, args } if name == "Secret" && args.len() == 1 => {
                cur = &args[0];
            }
            TypeExpr::Generic { .. } | TypeExpr::Array { .. } => break,
        }
    }
    cur
}

pub(crate) fn jit_type_of(
    ty: &TypeExpr,
    units: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, RecordLayout>,
    choices: &BTreeMap<String, ChoiceLayout>,
) -> JitType {
    match unwrap_unit_type(ty, units) {
        TypeExpr::Named(n) if records.contains_key(n) => JitType::Record(n.clone()),
        TypeExpr::Named(n) if choices.contains_key(n) => JitType::Choice(n.clone()),
        other => JitType::Scalar(scalar_of_type_expr(other, units)),
    }
}

struct JitBuildState<'a> {
    jit_module: JITModule,
    target_triple: String,
    ptr_ty: Type,
    frontend_config: TargetFrontendConfig,
    registered_symbols: BTreeSet<&'static str>,
    units: BTreeMap<String, TypeExpr>,
    record_decls: BTreeMap<String, RecordDecl>,
    choice_decls: BTreeMap<String, ChoiceDecl>,
    records: BTreeMap<String, RecordLayout>,
    choices: BTreeMap<String, ChoiceLayout>,
    variants: BTreeMap<String, (String, usize)>,
    module_uses_decimal: bool,
    fns: Vec<&'a FnDecl>,
    extern_fns: Vec<&'a FnSig>,
}

impl<'a> JitBuildState<'a> {
    pub fn prepare(sal_mod: &'a Module) -> Result<Self, JitError> {
        Self::prepare_for_entries(sal_mod, None)
    }

    fn make_sig(&self, sig: &FnSig, is_extern: bool) -> (Signature, Vec<JitType>, JitType) {
        let mut clif_sig = self.jit_module.make_signature();
        let mut param_tys = Vec::with_capacity(sig.params.len());
        for p in &sig.params {
            let jty = jit_type_of(&p.ty, &self.units, &self.records, &self.choices);
            let clif_ty = match &jty {
                JitType::Scalar(_) if p.mode == ParamMode::Edit => self.ptr_ty,
                JitType::Scalar(s) => clif_type_of(*s),
                JitType::Record(_) | JitType::Choice(_) => self.ptr_ty,
            };
            clif_sig.params.push(AbiParam::new(clif_ty));
            param_tys.push(jty);
        }
        let ret_ty = jit_type_of(&sig.ret, &self.units, &self.records, &self.choices);
        match &ret_ty {
            JitType::Record(_) | JitType::Choice(_) => {
                clif_sig.params.push(AbiParam::new(self.ptr_ty));
                clif_sig.returns.push(AbiParam::new(types::I64));
            }
            JitType::Scalar(_)
                if is_extern
                    && matches!(unwrap_unit_type(&sig.ret, &self.units), TypeExpr::Named(n) if n == "Unit") => {}
            JitType::Scalar(s) => clif_sig.returns.push(AbiParam::new(clif_type_of(*s))),
        }
        (clif_sig, param_tys, ret_ty)
    }

    pub fn finish(mut self, start: Instant) -> Result<CompiledModule, JitError> {
        let mut func_ids: BTreeMap<String, FuncId> = BTreeMap::new();
        let mut fn_sigs: BTreeMap<String, &FnSig> = BTreeMap::new();
        for sig in &self.extern_fns {
            if !self.registered_symbols.contains(sig.name.as_str()) {
                return Err(JitError::Module(format!(
                    "unresolved extern function `{}` (not registered in JIT runtime)",
                    sig.name
                )));
            }
            let (clif_sig, _, _) = self.make_sig(sig, true);
            let id = self.jit_module.declare_function(&sig.name, Linkage::Import, &clif_sig)
                .map_err(|e| JitError::Module(format!("import `{}`: {e}", sig.name)))?;
            func_ids.insert(sig.name.clone(), id);
            fn_sigs.insert(sig.name.clone(), *sig);
        }

        let mut exports: BTreeMap<String, ExportedFn> = BTreeMap::new();
        let mut declared: Vec<(&FnDecl, FuncId, Signature, JitType)> = Vec::with_capacity(self.fns.len());
        for f in &self.fns {
            let (clif_sig, param_tys, ret_ty) = self.make_sig(&f.sig, false);
            let id = self.jit_module.declare_function(&f.sig.name, Linkage::Export, &clif_sig)
                .map_err(|e| JitError::Module(e.to_string()))?;
            func_ids.insert(f.sig.name.clone(), id);
            fn_sigs.insert(f.sig.name.clone(), &f.sig);
            let has_edit_param = f.sig.params.iter().any(|p| p.mode == ParamMode::Edit);
            exports.insert(
                f.sig.name.clone(),
                ExportedFn { func_id: id, params: param_tys, ret: ret_ty.clone(), has_edit_param },
            );
            declared.push((*f, id, clif_sig, ret_ty));
        }

        let env = LowerEnv {
            units: &self.units, records: &self.records, record_decls: &self.record_decls,
            choice_decls: &self.choice_decls, choices: &self.choices, variants: &self.variants,
            func_ids: &func_ids, fn_sigs: &fn_sigs, ptr_ty: self.ptr_ty,
            frontend_config: self.frontend_config, module_uses_decimal: self.module_uses_decimal, mode: ClifTargetMode::Jit,
        };
        let mut builtin_cache = BuiltinCache::new(ClifTargetMode::Jit.data_linkage());
        let mut ctx = self.jit_module.make_context();
        let mut fn_ctx = FunctionBuilderContext::new();
        for (f, func_id, sig, ret_ty) in declared {
            ctx.func.signature = sig;
            lower_function(&mut ctx.func, &mut fn_ctx, &mut self.jit_module, &env, &mut builtin_cache, f, ret_ty)?;
            self.jit_module.define_function(func_id, &mut ctx)
                .map_err(|e| JitError::Module(format!("define `{}`: {e}", f.sig.name)))?;
            self.jit_module.clear_context(&mut ctx);
        }

        self.jit_module.finalize_definitions().map_err(|e| JitError::Module(e.to_string()))?;
        Ok(CompiledModule {
            module: self.jit_module,
            exports,
            compile_micros: start.elapsed().as_micros(),
            target_triple: self.target_triple,
        })
    }
    pub fn prepare_for_entries(
        sal_mod: &'a Module,
        entries: Option<&[&str]>,
    ) -> Result<Self, JitError> {
        let mut flag_builder = settings::builder();
        flag_builder.set("opt_level", "speed").map_err(|e| JitError::Isa(e.to_string()))?;
        flag_builder
            .set("use_colocated_libcalls", "false")
            .map_err(|e| JitError::Isa(e.to_string()))?;
        let is_pic = if cfg!(target_arch = "x86_64") { "true" } else { "false" };
        flag_builder.set("is_pic", is_pic).map_err(|e| JitError::Isa(e.to_string()))?;
        let isa = cranelift_native::builder()
            .map_err(|e| JitError::Isa(e.to_string()))?
            .finish(settings::Flags::new(flag_builder))
            .map_err(|e| JitError::Isa(e.to_string()))?;
        let target_triple = isa.triple().to_string();
        let frontend_config = isa.frontend_config();
        let ptr_ty = isa.pointer_type();
        let mut builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        let mut registered_symbols = BTreeSet::new();
        for (name, ptr) in crate::runtime::runtime_symbols() {
            builder.symbol(name, ptr);
            registered_symbols.insert(name);
        }

        let mut units = BTreeMap::new();
        let mut record_decls = BTreeMap::new();
        let mut choice_decls = BTreeMap::new();
        let mut fns: Vec<&FnDecl> = Vec::new();
        let mut extern_fns: Vec<&FnSig> = Vec::new();
        for item in &sal_mod.items {
            match item {
                Item::Unit(u) => { units.insert(u.name.clone(), u.base.clone()); }
                Item::Record(r) => { record_decls.insert(r.name.clone(), r.clone()); }
                Item::Choice(c) => { choice_decls.insert(c.name.clone(), c.clone()); }
                Item::Fn(f) => fns.push(f),
                Item::ExternFn(sig) => extern_fns.push(sig),
                Item::Interface(_) => {}
            }
        }
        if let Some(roots) = entries {
            let (reachable_fns, reachable_callees) = reach::reachable_call_targets(&fns, roots)?;
            fns.retain(|f| reachable_fns.contains(f.sig.name.as_str()));
            extern_fns.retain(|sig| reachable_callees.contains(sig.name.as_str()));
        }

        let (records, choices, variants) =
            build_aggregate_layouts(&units, &record_decls, &choice_decls)?;
        Ok(Self {
            jit_module: JITModule::new(builder), target_triple, ptr_ty, frontend_config,
            registered_symbols, units, record_decls, choice_decls, records, choices, variants,
            module_uses_decimal: dec_scope::module_uses_decimal(sal_mod), fns, extern_fns,
        })
    }
}

pub fn compile_module_native(sal_mod: &Module) -> Result<CompiledModule, JitError> {
    let start = Instant::now();
    JitBuildState::prepare(sal_mod)?.finish(start)
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_codegen::binemit::Reloc;
    use sal_core::{check_module, parse_module};

    #[test]
    fn jit_literals_use_long_range_relocations() -> Result<(), String> {
        let src = "function entry() returns Int\n  effects none\ndo\n  let d: Decimal = 0.125\n  let s = \"hello-reloc\"\n  return stringLength(s) + decimalMantissa(d)\nend\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        check_module(&module).map_err(|e| e.to_string())?;

        let mut state = JitBuildState::prepare(&module).map_err(|e| e.to_string())?;
        assert!(!state.jit_module.isa().flags().use_colocated_libcalls(), "colocated libcalls must be disabled");
        if cfg!(target_arch = "x86_64") {
            assert!(state.jit_module.isa().flags().is_pic(), "x86_64 JIT must enable PIC");
        }
        let mut func_ids = BTreeMap::new();
        let mut fn_sigs = BTreeMap::new();
        let mut declared = Vec::new();
        for f in &state.fns {
            let (clif_sig, _, ret_ty) = state.make_sig(&f.sig, false);
            let id = state.jit_module.declare_function(&f.sig.name, Linkage::Export, &clif_sig).map_err(|e| e.to_string())?;
            func_ids.insert(f.sig.name.clone(), id);
            fn_sigs.insert(f.sig.name.clone(), &f.sig);
            declared.push((*f, clif_sig, ret_ty));
        }
        let env = LowerEnv {
            units: &state.units, records: &state.records, record_decls: &state.record_decls,
            choice_decls: &state.choice_decls, choices: &state.choices, variants: &state.variants,
            func_ids: &func_ids, fn_sigs: &fn_sigs, ptr_ty: state.ptr_ty,
            frontend_config: state.frontend_config, module_uses_decimal: state.module_uses_decimal, mode: ClifTargetMode::Jit,
        };
        let mut cache = BuiltinCache::new(ClifTargetMode::Jit.data_linkage());
        let mut ctx = state.jit_module.make_context();
        let mut fn_ctx = FunctionBuilderContext::new();
        for (f, sig, ret_ty) in declared {
            ctx.func.signature = sig;
            lower_function(&mut ctx.func, &mut fn_ctx, &mut state.jit_module, &env, &mut cache, f, ret_ty).map_err(|e| e.to_string())?;
            let compiled = ctx.compile(state.jit_module.isa(), &mut cranelift_codegen::control::ControlPlane::default()).map_err(|e| format!("{e:?}"))?;
            for reloc in compiled.buffer.relocs() {
                assert!(
                    !matches!(reloc.kind, Reloc::X86PCRel4 | Reloc::Aarch64AdrPrelPgHi21),
                    "short-range reloc {:?} panics with TryFromIntError when >2 GiB apart",
                    reloc.kind
                );
            }
            state.jit_module.clear_context(&mut ctx);
        }
        let compiled = compile_module_native(&module).map_err(|e| e.to_string())?;
        assert_eq!(compiled.call_i64("entry", &[]).map_err(|e| e.to_string())?, 136);
        Ok(())
    }
}

mod reach;

/// Compile only the functions and externs transitively reachable from `entries`.
pub fn compile_module_native_entries(sal_mod: &Module, entries: &[&str]) -> Result<CompiledModule, JitError> {
    let start = Instant::now();
    JitBuildState::prepare_for_entries(sal_mod, Some(entries))?.finish(start)
}

/// Compile only the functions and externs transitively reachable from a single `entry` function.
pub fn compile_module_native_for_entry(sal_mod: &Module, entry: &str) -> Result<CompiledModule, JitError> {
    compile_module_native_entries(sal_mod, &[entry])
}

pub(crate) mod contracts;
