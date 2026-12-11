#![forbid(unsafe_code)]
//! Standalone native AOT object file builder (`cranelift-object`) and system linker helpers.

mod link;

pub use link::{build_runtime_staticlib, object_needs_sal_runtime};

use crate::jit::builtins::BuiltinCache;
use crate::jit::checked::ClifTargetMode;
use crate::jit::dec_scope::module_uses_decimal;
use crate::jit::layout::build_aggregate_layouts;
use crate::jit::lower::{LowerEnv, RecordLayout, lower_function};
use crate::jit::{ChoiceLayout, JitError, JitType, clif_type_of, jit_type_of, unwrap_unit_type};
use cranelift_codegen::ir::{AbiParam, Signature, Type, types};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{FuncId, Linkage, Module as ClifModule};
use cranelift_object::{ObjectBuilder, ObjectModule};
pub(crate) use link::run_tool_capture;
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

struct CollectedItems<'a> {
    units: BTreeMap<String, TypeExpr>,
    record_decls: BTreeMap<String, RecordDecl>,
    choice_decls: BTreeMap<String, ChoiceDecl>,
    extern_fns: Vec<&'a FnSig>,
    fns: Vec<&'a FnDecl>,
}

struct DeclaredObjectFns<'a> {
    func_ids: BTreeMap<String, FuncId>,
    fn_sigs: BTreeMap<String, &'a FnSig>,
    ordered: Vec<(&'a FnDecl, FuncId, Signature, JitType)>,
    exports: Vec<String>,
}

fn collect_module_items(sal_mod: &Module) -> CollectedItems<'_> {
    let mut units = BTreeMap::new();
    let mut record_decls = BTreeMap::new();
    let mut choice_decls = BTreeMap::new();
    let mut extern_fns = Vec::new();
    let mut fns = Vec::new();
    for item in &sal_mod.items {
        match item {
            Item::Unit(u) => {
                units.insert(u.name.clone(), u.base.clone());
            }
            Item::Record(r) => {
                record_decls.insert(r.name.clone(), r.clone());
            }
            Item::Choice(c) => {
                choice_decls.insert(c.name.clone(), c.clone());
            }
            Item::ExternFn(sig) => extern_fns.push(sig),
            Item::Fn(f) => fns.push(f),
            Item::Interface(_) | Item::Test(_) => {}
        }
    }
    CollectedItems {
        units,
        record_decls,
        choice_decls,
        extern_fns,
        fns,
    }
}

// @sace-calls extern_symbol
// @sace-calls object_symbol
fn declare_object_functions<'a>(
    obj_mod: &mut ObjectModule,
    items: &CollectedItems<'a>,
    records: &BTreeMap<String, RecordLayout>,
    choices: &BTreeMap<String, ChoiceLayout>,
    ptr_ty: Type,
) -> Result<DeclaredObjectFns<'a>, AotError> {
    let make_sig = |m: &ObjectModule, sig: &FnSig, is_extern: bool| {
        let mut clif_sig = m.make_signature();
        for p in &sig.params {
            let jty = jit_type_of(&p.ty, &items.units, records, choices);
            let ty = match &jty {
                JitType::Scalar(_) if p.mode == ParamMode::Edit => ptr_ty,
                JitType::Scalar(s) => clif_type_of(*s),
                JitType::Record(_) | JitType::Choice(_) | JitType::Array(..) => ptr_ty,
            };
            clif_sig.params.push(AbiParam::new(ty));
        }
        let ret_ty = jit_type_of(&sig.ret, &items.units, records, choices);
        match &ret_ty {
            JitType::Record(_) | JitType::Choice(_) | JitType::Array(..) => {
                clif_sig.params.push(AbiParam::new(ptr_ty));
                clif_sig.returns.push(AbiParam::new(types::I64));
            }
            JitType::Scalar(_)
                if is_extern
                    && matches!(unwrap_unit_type(&sig.ret, &items.units), TypeExpr::Named(n) if n == "Unit") => {}
            JitType::Scalar(s) => clif_sig.returns.push(AbiParam::new(clif_type_of(*s))),
        }
        (clif_sig, ret_ty)
    };

    let mut func_ids = BTreeMap::new();
    let mut fn_sigs = BTreeMap::new();
    for ext in &items.extern_fns {
        let (sig, _) = make_sig(obj_mod, ext, true);
        let id = obj_mod
            .declare_function(extern_symbol(&ext.name), Linkage::Import, &sig)
            .map_err(|e| AotError::Module(format!("import `{}`: {e}", ext.name)))?;
        func_ids.insert(ext.name.clone(), id);
        fn_sigs.insert(ext.name.clone(), *ext);
    }

    let mut ordered = Vec::with_capacity(items.fns.len());
    let mut exports = Vec::with_capacity(items.fns.len());
    for f in &items.fns {
        let (sig, ret_ty) = make_sig(obj_mod, &f.sig, false);
        let symbol = object_symbol(&f.sig.name);
        let id = obj_mod
            .declare_function(&symbol, Linkage::Export, &sig)
            .map_err(|e| AotError::Module(format!("declare `{}`: {e}", f.sig.name)))?;
        func_ids.insert(f.sig.name.clone(), id);
        fn_sigs.insert(f.sig.name.clone(), &f.sig);
        ordered.push((*f, id, sig, ret_ty));
        exports.push(symbol);
    }
    Ok(DeclaredObjectFns {
        func_ids,
        fn_sigs,
        ordered,
        exports,
    })
}

/// Prefix of mangled namespaced symbols (shared with the SAL-MIR / LLVM object backend).
const NS_SYMBOL_PREFIX: &str = "sal_ns_";

/// Object-file symbol of a SAL function: namespaced names (`bank::open`) become the C identifier
/// `sal_ns_4bank4open` (length-prefixed segments, as in the LLVM backend); top-level names are
/// unchanged unless they would collide with that prefix.
#[must_use]
pub fn object_symbol(name: &str) -> String {
    if !name.contains("::") && !name.starts_with(NS_SYMBOL_PREFIX) {
        return name.to_string();
    }
    name.split("::").fold(NS_SYMBOL_PREFIX.to_string(), |mut out, segment| {
        out.push_str(&segment.len().to_string());
        out.push_str(segment);
        out
    })
}

/// Link-time symbol of an `extern` function: its unqualified C name, even inside a namespace.
fn extern_symbol(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

/// Compile a checked SAL module into a standalone relocatable native object file (`.o`).
/// Namespaces are resolved and generics monomorphized first; `test` items are skipped.
// @sace-calls monomorphize
pub fn compile_module_object(sal_mod: &Module) -> Result<AotArtifact, AotError> {
    let start = Instant::now();
    let resolved = crate::jit::monomorphize(sal_mod).map_err(|e| match e {
        JitError::Lower { function, message } => AotError::Lower { function, message },
        other => AotError::Module(other.to_string()),
    })?;
    let sal_mod = &resolved;
    let mut flag_builder = settings::builder();
    flag_builder
        .set("opt_level", "speed")
        .map_err(|e| AotError::Isa(e.to_string()))?;
    flag_builder
        .set("is_pic", "true")
        .map_err(|e| AotError::Isa(e.to_string()))?;
    let isa_builder = cranelift_native::builder().map_err(|e| AotError::Isa(e.to_string()))?;
    let isa = isa_builder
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

    let map_err = |err: JitError| match err {
        JitError::Isa(m) => AotError::Isa(m),
        JitError::Lower { function, message } => AotError::Lower { function, message },
        other => AotError::Module(other.to_string()),
    };

    let items = collect_module_items(sal_mod);
    let (records, choices, variants) =
        build_aggregate_layouts(&items.units, &items.record_decls, &items.choice_decls)
            .map_err(map_err)?;
    let declared = declare_object_functions(&mut obj_mod, &items, &records, &choices, ptr_ty)?;
    let env = LowerEnv {
        units: &items.units,
        records: &records,
        record_decls: &items.record_decls,
        choice_decls: &items.choice_decls,
        choices: &choices,
        variants: &variants,
        func_ids: &declared.func_ids,
        fn_sigs: &declared.fn_sigs,
        ptr_ty,
        frontend_config,
        module_uses_decimal: module_uses_decimal(sal_mod),
        mode: ClifTargetMode::Aot,
        uses_own: crate::jit::module_uses_own(sal_mod),
    };
    let mut builtins = BuiltinCache::new(ClifTargetMode::Aot.data_linkage());
    let mut clif_ctx = obj_mod.make_context();
    let mut fn_ctx = FunctionBuilderContext::new();
    for (decl, func_id, sig, ret_ty) in declared.ordered {
        clif_ctx.func.signature = sig;
        lower_function(
            &mut clif_ctx.func,
            &mut fn_ctx,
            &mut obj_mod,
            &env,
            &mut builtins,
            decl,
            ret_ty,
        )
        .map_err(map_err)?;
        obj_mod
            .define_function(func_id, &mut clif_ctx)
            .map_err(|e| AotError::Module(format!("define `{}`: {e}", decl.sig.name)))?;
        obj_mod.clear_context(&mut clif_ctx);
    }

    let product = obj_mod.finish();
    let object_bytes = product
        .emit()
        .map_err(|e| AotError::ObjectEmit(e.to_string()))?;
    Ok(AotArtifact {
        object_bytes,
        target_triple,
        compile_micros: start.elapsed().as_micros(),
        exports: declared.exports,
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

/// Return `true` if raw relocatable object bytes reference any `sal_rt_*` runtime symbol.
#[must_use]
pub fn object_bytes_need_sal_runtime(object_bytes: &[u8]) -> bool {
    object_bytes.windows(7).any(|w| w == b"sal_rt_")
}

impl AotArtifact {
    /// Return `true` if this object artifact references any `sal_rt_*` runtime symbol.
    #[must_use]
    pub fn needs_sal_runtime(&self) -> bool {
        object_bytes_need_sal_runtime(&self.object_bytes)
    }
}

/// Companion `libsal_rt.a` static archive and native linker flags emitted beside an AOT `.o`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeLinkInfo {
    pub archive_path: std::path::PathBuf,
    pub native_flags: Vec<String>,
}

/// If `obj_path` references `sal_rt_*`, build `libsal_rt.a` beside it and return link metadata.
pub fn ensure_runtime_staticlib_for_object(
    obj_path: &Path,
) -> Result<Option<RuntimeLinkInfo>, AotError> {
    if !link::object_needs_sal_runtime(obj_path, "")? {
        return Ok(None);
    }
    let archive_path = obj_path.with_file_name("libsal_rt.a");
    let native_flags = build_runtime_staticlib(&archive_path)?;
    Ok(Some(RuntimeLinkInfo {
        archive_path,
        native_flags,
    }))
}
