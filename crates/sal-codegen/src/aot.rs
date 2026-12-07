#![forbid(unsafe_code)]
//! Standalone native AOT object file builder (`cranelift-object`) and system linker helpers.

mod agg;
mod dec_scope;
mod decimal;
mod expr;
mod layout;
mod link;
mod lower;
mod match_stmt;
mod place;

pub use link::build_runtime_staticlib;

use crate::jit::{ClifScalar, clif_type_of, unwrap_unit_type};
use cranelift_codegen::ir::{AbiParam, Signature, Type};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{FuncId, Linkage, Module as ClifModule};
use cranelift_object::{ObjectBuilder, ObjectModule};
use dec_scope::aot_module_uses_decimal;
use decimal::AotRuntimeImports;
use layout::{AotChoiceMeta, AotRecordMeta, AotTypeKind, build_aggregate_layouts, classify_aot_type};
use link::{object_needs_sal_runtime, run_tool_capture};
use lower::{AotContext, AotFnMeta, lower_object_fn};
use sal_core::ast::{ChoiceDecl, FnDecl, FnSig, Item, Module, ParamMode, RecordDecl, TypeExpr};
use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::Path;
use std::time::Instant;
use thiserror::Error;

/// Errors returned while compiling a SAL module into a native object file or linking it.
#[derive(Debug, Error)]
pub enum AotError {
    #[error("Cranelift ISA configuration error: {0}")]
    Isa(String),
    #[error("Cranelift object module error: {0}")]
    Module(String),
    #[error("object file emission error: {0}")]
    ObjectEmit(String),
    #[error("AOT lowering error in `{function}`: {message}")]
    Lower { function: String, message: String },
    #[error("I/O error during AOT build: {0}")]
    Io(String),
    #[error("external tool `{tool}` failed ({status}): {stderr}")]
    ToolFailed {
        tool: String,
        status: String,
        stderr: String,
    },
}

/// Output of compiling a verified SAL module into a relocatable native object file (`.o`).
#[derive(Debug, Clone)]
pub struct AotArtifact {
    pub object_bytes: Vec<u8>,
    pub target_triple: String,
    pub compile_micros: u128,
    pub exports: Vec<String>,
}

struct DeclaredObjectFns<'a> {
    funcs: BTreeMap<String, AotFnMeta<'a>>,
    ordered: Vec<(&'a FnDecl, FuncId, Signature)>,
}

struct CollectedItems<'a> {
    units: BTreeMap<String, TypeExpr>,
    records: Vec<&'a RecordDecl>,
    choices: Vec<&'a ChoiceDecl>,
    extern_fns: Vec<&'a FnSig>,
    fns: Vec<&'a FnDecl>,
}

fn collect_module_items(sal_mod: &Module) -> CollectedItems<'_> {
    let mut units = BTreeMap::new();
    let mut records = Vec::new();
    let mut choices = Vec::new();
    let mut extern_fns = Vec::new();
    let mut fns = Vec::new();
    for item in &sal_mod.items {
        match item {
            Item::Unit(u) => {
                units.insert(u.name.clone(), u.base.clone());
            }
            Item::Record(r) => records.push(r),
            Item::Choice(c) => choices.push(c),
            Item::ExternFn(sig) => extern_fns.push(sig),
            Item::Fn(f) => fns.push(f),
            Item::Interface(_) => {}
        }
    }
    CollectedItems {
        units,
        records,
        choices,
        extern_fns,
        fns,
    }
}

fn declare_object_functions<'a>(
    obj_mod: &mut ObjectModule,
    extern_fns: &[&'a FnSig],
    fn_decls: &[&'a FnDecl],
    units: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, AotRecordMeta>,
    choices: &BTreeMap<String, AotChoiceMeta>,
    ptr_ty: Type,
) -> Result<DeclaredObjectFns<'a>, AotError> {
    let make_sig = |obj: &ObjectModule, sig: &FnSig, is_extern: bool| {
        let mut clif_sig = obj.make_signature();
        for p in &sig.params {
            let ty = match classify_aot_type(&p.ty, units, records, choices) {
                AotTypeKind::Record(_) | AotTypeKind::Choice(_) => ptr_ty,
                AotTypeKind::Scalar(_) if p.mode == ParamMode::Edit => ptr_ty,
                AotTypeKind::Scalar(s) => clif_type_of(s),
            };
            clif_sig.params.push(AbiParam::new(ty));
        }
        let ret_kind = classify_aot_type(&sig.ret, units, records, choices);
        let ret_scalar = match &ret_kind {
            AotTypeKind::Record(_) | AotTypeKind::Choice(_) => {
                clif_sig.params.push(AbiParam::new(ptr_ty));
                clif_sig
                    .returns
                    .push(AbiParam::new(clif_type_of(ClifScalar::Handle)));
                ClifScalar::Handle
            }
            AotTypeKind::Scalar(s) => {
                let is_extern_unit = is_extern
                    && matches!(unwrap_unit_type(&sig.ret, units), TypeExpr::Named(n) if n == "Unit");
                if !is_extern_unit {
                    clif_sig.returns.push(AbiParam::new(clif_type_of(*s)));
                }
                *s
            }
        };
        (clif_sig, ret_kind, ret_scalar)
    };

    let mut funcs = BTreeMap::new();
    for ext in extern_fns {
        let (sig, ret_kind, ret_scalar) = make_sig(obj_mod, ext, true);
        let id = obj_mod
            .declare_function(&ext.name, Linkage::Import, &sig)
            .map_err(|e| AotError::Module(format!("import `{}`: {e}", ext.name)))?;
        funcs.insert(
            ext.name.clone(),
            AotFnMeta {
                sig: ext,
                id,
                ret_kind,
                ret_scalar,
            },
        );
    }
    let mut ordered = Vec::with_capacity(fn_decls.len());
    for f in fn_decls {
        let (sig, ret_kind, ret_scalar) = make_sig(obj_mod, &f.sig, false);
        let id = obj_mod
            .declare_function(&f.sig.name, Linkage::Export, &sig)
            .map_err(|e| AotError::Module(e.to_string()))?;
        funcs.insert(
            f.sig.name.clone(),
            AotFnMeta {
                sig: &f.sig,
                id,
                ret_kind,
                ret_scalar,
            },
        );
        ordered.push((*f, id, sig));
    }
    Ok(DeclaredObjectFns { funcs, ordered })
}

/// Compile a verified SAL [`Module`] into a standalone PIC native object file (`.o`).
pub fn compile_module_object(sal_mod: &Module) -> Result<AotArtifact, AotError> {
    let start = Instant::now();
    let mut flag_builder = settings::builder();
    flag_builder
        .set("opt_level", "speed")
        .map_err(|e| AotError::Isa(e.to_string()))?;
    flag_builder
        .set("is_pic", "true")
        .map_err(|e| AotError::Isa(e.to_string()))?;
    let isa = cranelift_native::builder()
        .map_err(|e| AotError::Isa(e.to_string()))?
        .finish(settings::Flags::new(flag_builder))
        .map_err(|e| AotError::Isa(e.to_string()))?;
    let target_triple = isa.triple().to_string();
    let frontend_config = isa.frontend_config();
    let ptr_ty = isa.pointer_type();
    let builder = ObjectBuilder::new(
        isa,
        "sal_aot_module",
        cranelift_module::default_libcall_names(),
    )
    .map_err(|e| AotError::Module(e.to_string()))?;
    let mut obj_mod = ObjectModule::new(builder);

    let items = collect_module_items(sal_mod);
    let layouts = build_aggregate_layouts(&items.records, &items.choices, &items.units)?;
    let module_uses_decimal = aot_module_uses_decimal(sal_mod, &layouts, &items.units);
    let declared = declare_object_functions(
        &mut obj_mod,
        &items.extern_fns,
        &items.fns,
        &items.units,
        &layouts.records,
        &layouts.choices,
        ptr_ty,
    )?;

    let aot_ctx = AotContext {
        units: &items.units,
        records: &layouts.records,
        choices: &layouts.choices,
        variants: &layouts.variants,
        funcs: &declared.funcs,
        ptr_ty,
        module_uses_decimal,
    };
    let mut rt_imports = AotRuntimeImports::new();
    let mut clif_ctx = obj_mod.make_context();
    let mut fn_ctx = FunctionBuilderContext::new();
    let mut exports = Vec::with_capacity(declared.ordered.len());

    for (decl, func_id, sig) in declared.ordered {
        let name = &decl.sig.name;
        let Some(meta) = declared.funcs.get(name) else {
            return Err(AotError::Module(format!("missing metadata for `{name}`")));
        };
        clif_ctx.func.signature = sig;
        lower_object_fn(
            &mut clif_ctx.func,
            &mut fn_ctx,
            &mut obj_mod,
            &aot_ctx,
            &mut rt_imports,
            decl,
            meta,
            frontend_config,
        )?;
        obj_mod
            .define_function(func_id, &mut clif_ctx)
            .map_err(|e| AotError::Module(format!("define `{name}`: {e}")))?;
        obj_mod.clear_context(&mut clif_ctx);
        exports.push(name.clone());
    }

    let product = obj_mod.finish();
    let object_bytes = product
        .emit()
        .map_err(|e| AotError::ObjectEmit(e.to_string()))?;
    Ok(AotArtifact {
        object_bytes,
        target_triple,
        compile_micros: start.elapsed().as_micros(),
        exports,
    })
}

/// Package a compiled `.o` object file into a static library archive (`.a`) via `ar rcs`.
pub fn link_static_lib(obj_path: &Path, archive_path: &Path) -> Result<(), AotError> {
    let _ = run_tool_capture(
        OsStr::new("ar"),
        &[
            OsStr::new("rcs"),
            archive_path.as_os_str(),
            obj_path.as_os_str(),
        ],
    )?;
    Ok(())
}

/// Link a compiled `.o` object file with extra static archives, linker flags, and a C `main` harness.
pub fn link_c_harness_with_libs(
    obj_path: &Path,
    extra_libs: &[&Path],
    extra_flags: &[String],
    c_main: &str,
    exe_path: &Path,
) -> Result<(), AotError> {
    let mut harness_name = exe_path
        .file_name()
        .map(OsString::from)
        .unwrap_or_else(|| OsString::from("sal_aot"));
    harness_name.push(".harness.c");
    let c_path = exe_path.with_file_name(harness_name);
    fs::write(&c_path, c_main)
        .map_err(|e| AotError::Io(format!("write C harness `{}`: {e}", c_path.display())))?;
    let mut args: Vec<&OsStr> = Vec::with_capacity(4 + extra_libs.len() + extra_flags.len());
    args.push(c_path.as_os_str());
    args.push(obj_path.as_os_str());
    for lib in extra_libs {
        args.push(lib.as_os_str());
    }
    for flag in extra_flags {
        args.push(OsStr::new(flag));
    }
    args.push(OsStr::new("-o"));
    args.push(exe_path.as_os_str());
    let link_res = run_tool_capture(OsStr::new("cc"), &args);
    let _ = fs::remove_file(&c_path);
    link_res.map(|_| ())
}

/// Link a compiled `.o` object file with a C `main` harness into a standalone executable via `cc`.
///
/// Automatically links the SAL C-ABI runtime staticlib when the object or harness references `sal_rt_*`.
pub fn link_c_harness(obj_path: &Path, c_main: &str, exe_path: &Path) -> Result<(), AotError> {
    if !object_needs_sal_runtime(obj_path, c_main)? {
        return link_c_harness_with_libs(obj_path, &[], &[], c_main, exe_path);
    }
    let mut rt_name = OsString::from("lib");
    rt_name.push(exe_path.file_name().unwrap_or_else(|| OsStr::new("sal_aot")));
    rt_name.push("_sal_rt.a");
    let rt_path = exe_path.with_file_name(rt_name);
    let flags = build_runtime_staticlib(&rt_path)?;
    let link_res = link_c_harness_with_libs(obj_path, &[&rt_path], &flags, c_main, exe_path);
    let _ = fs::remove_file(&rt_path);
    link_res
}
