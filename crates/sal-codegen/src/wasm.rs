#![forbid(unsafe_code)]
//! Zero-dependency, pure-Rust WebAssembly 1.0 binary emitter for SAL.

mod agg;
mod agg_eq;
mod arrays;
mod bits;
mod checked;
mod control;
mod decimal;
mod encode;
mod es_bridge;
mod expr;
mod host;
mod layout;
mod lower;
mod lower_ctrl;
mod numeric;
mod p112;

use decimal::{rt_import_signature, wasm_module_uses_decimal};
use encode::{
    CallTarget, ExportKind, FuncBody, FuncType, ImportFunc, RawFuncBody, ValType,
    encode_wasm_module, intern_func_type,
};
pub use host::run_wasm_with_runtime;
use layout::build_agg_layouts;
use lower::lower_wasm_function;
pub(crate) use numeric::{WasmScalar, peel_unit_with, scalar_kind_with, wasm_val_type};
use sal_core::ast::{ChoiceDecl, FnDecl, FnSig, Item, Module, ParamMode, RecordDecl, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;
use thiserror::Error;

/// Errors produced when emitting or executing a WebAssembly 1.0 binary from a SAL module.
#[derive(Debug, Error)]
pub enum WasmError {
    #[error("WASM lowering error in `{function}`: {message}")]
    Lower { function: String, message: String },
    #[error("WASM runtime trap in `{function}`: {message}")]
    Trap { function: String, message: String },
    #[error("WASM module error: {0}")]
    Module(String),
}

/// Compiled WebAssembly 1.0 binary module and ES2022 host loader.
#[derive(Debug, Clone)]
pub struct WasmArtifact {
    pub bytes: Vec<u8>,
    pub js_loader: String,
    pub compile_micros: u128,
    pub exports: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum AggKind {
    Record(String),
    Choice(String),
    /// Fixed-size `Array<T, N>`: `N` contiguous element slots (8 bytes per scalar).
    Array(Box<WasmType>, u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum WasmType {
    Scalar(WasmScalar),
    Agg(AggKind),
}

#[derive(Debug, Clone)]
pub(crate) struct FieldSlot {
    pub(crate) offset: u32,
    pub(crate) ty: WasmType,
}

#[derive(Debug, Clone)]
pub(crate) struct MemoryShape {
    pub(crate) fields: BTreeMap<String, FieldSlot>,
    pub(crate) order: Vec<(String, FieldSlot)>,
    pub(crate) byte_len: u32,
}

#[derive(Debug, Clone)]
pub(crate) struct VariantShape {
    pub(crate) name: String,
    pub(crate) tag: i64,
    pub(crate) fields: BTreeMap<String, FieldSlot>,
    pub(crate) order: Vec<(String, FieldSlot)>,
}

#[derive(Debug, Clone)]
pub(crate) struct ChoiceShape {
    pub(crate) variants: Vec<VariantShape>,
    pub(crate) byte_len: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum RetShape {
    Void,
    Scalar(WasmScalar),
    Sret(AggKind),
}

#[derive(Debug, Clone)]
pub(crate) struct FnDescriptor<'a> {
    pub(crate) decl: &'a FnDecl,
    pub(crate) defined_idx: u32,
    pub(crate) ret: RetShape,
}

#[derive(Debug, Clone)]
pub(crate) struct ExternDescriptor<'a> {
    pub(crate) sig: &'a FnSig,
    pub(crate) func_type: FuncType,
    pub(crate) ret: RetShape,
}

pub(crate) struct WasmEnv<'a> {
    pub(crate) units: BTreeMap<String, TypeExpr>,
    pub(crate) shapes: BTreeMap<String, MemoryShape>,
    pub(crate) choices: BTreeMap<String, ChoiceShape>,
    pub(crate) variants: BTreeMap<String, (String, usize)>,
    pub(crate) fns: BTreeMap<String, FnDescriptor<'a>>,
    pub(crate) extern_fns: BTreeMap<String, ExternDescriptor<'a>>,
    pub(crate) module_uses_decimal: bool,
}

impl<'a> WasmEnv<'a> {
    pub fn peel_unit<'b>(&'b self, ty: &'b TypeExpr) -> &'b TypeExpr {
        peel_unit_with(ty, &self.units)
    }

    // @sace-calls slice_record
    pub fn lookup_agg(&self, ty: &TypeExpr) -> Option<AggKind> {
        match self.peel_unit(ty) {
            TypeExpr::Array { elem, size } => {
                let elem = match self.lookup_agg(elem) {
                    Some(kind) => WasmType::Agg(kind),
                    None => WasmType::Scalar(self.scalar_kind(elem)?),
                };
                Some(AggKind::Array(Box::new(elem), u32::try_from(*size).ok()?))
            }
            TypeExpr::Named(n) if self.shapes.contains_key(n) => Some(AggKind::Record(n.clone())),
            TypeExpr::Named(n) if self.choices.contains_key(n) => Some(AggKind::Choice(n.clone())),
            TypeExpr::Generic { name, args } if name == "Slice" && args.len() == 1 => {
                p112::slice_record(self.scalar_kind(&args[0])?).map(AggKind::Record)
            }
            _ => None,
        }
    }

    pub fn scalar_kind(&self, ty: &TypeExpr) -> Option<WasmScalar> {
        scalar_kind_with(ty, &self.units)
    }

    // @sace-calls heap_note
    pub fn classify_type(&self, ty: &TypeExpr) -> Result<WasmType, WasmError> {
        if let Some(agg) = self.lookup_agg(ty) {
            return Ok(WasmType::Agg(agg));
        }
        if let Some(scalar) = self.scalar_kind(ty) {
            return Ok(WasmType::Scalar(scalar));
        }
        let why = self.heap_note(ty);
        Err(WasmError::Lower {
            function: "<type>".to_string(),
            message: format!("unsupported WASM type `{ty}`{why}"),
        })
    }

    pub fn agg_byte_len(&self, kind: &AggKind) -> Result<u32, WasmError> {
        match kind {
            AggKind::Record(n) => self.shapes.get(n).map(|s| s.byte_len).ok_or_else(|| {
                WasmError::Lower { function: n.clone(), message: format!("unknown record `{n}`") }
            }),
            AggKind::Choice(n) => self.choices.get(n).map(|c| c.byte_len).ok_or_else(|| {
                WasmError::Lower { function: n.clone(), message: format!("unknown choice `{n}`") }
            }),
            AggKind::Array(elem, len) => self.elem_stride(elem)?.checked_mul(*len).ok_or_else(|| {
                WasmError::Lower { function: "<type>".to_string(), message: "array byte size overflow".to_string() }
            }),
        }
    }

    pub fn type_contains_decimal(&self, ty: &WasmType) -> bool {
        match ty {
            WasmType::Scalar(WasmScalar::Decimal) => true,
            WasmType::Scalar(_) => false,
            WasmType::Agg(kind) => self.agg_contains_decimal(kind),
        }
    }

    pub fn agg_contains_decimal(&self, kind: &AggKind) -> bool {
        match kind {
            AggKind::Array(elem, _) => self.type_contains_decimal(elem),
            AggKind::Record(n) => self.shapes.get(n).is_some_and(|s| {
                s.order.iter().any(|(_, slot)| self.type_contains_decimal(&slot.ty))
            }),
            AggKind::Choice(n) => self.choices.get(n).is_some_and(|c| {
                c.variants
                    .iter()
                    .any(|v| v.order.iter().any(|(_, slot)| self.type_contains_decimal(&slot.ty)))
            }),
        }
    }

    // @sace-calls heap_note
    pub fn classify_ret(&self, fn_name: &str, ty: &TypeExpr) -> Result<RetShape, WasmError> {
        if let Some(agg) = self.lookup_agg(ty) {
            return Ok(RetShape::Sret(agg));
        }
        if matches!(self.peel_unit(ty), TypeExpr::Named(n) if n == "Unit") {
            return Ok(RetShape::Void);
        }
        self.scalar_kind(ty)
            .map(RetShape::Scalar)
            .ok_or_else(|| WasmError::Lower {
                function: fn_name.to_string(),
                message: format!("unsupported WASM return type `{ty}`{}", self.heap_note(ty)),
            })
    }

        // @sace-calls heap_note
        pub fn classify_arg(
        &self,
        fn_name: &str,
        ty: &TypeExpr,
        mode: ParamMode,
    ) -> Result<ValType, WasmError> {
        if self.lookup_agg(ty).is_some() {
            return Ok(ValType::I32);
        }
        let scalar_vt = if matches!(self.peel_unit(ty), TypeExpr::Named(n) if n == "Unit") {
            Some(ValType::I64)
        } else {
            self.scalar_kind(ty).map(wasm_val_type)
        };
        match scalar_vt {
            Some(_) if mode == ParamMode::Edit => Ok(ValType::I32),
            Some(vt) => Ok(vt),
            None => Err(WasmError::Lower {
                function: fn_name.to_string(),
                message: format!("unsupported WASM parameter type `{ty}`{}", self.heap_note(ty)),
            }),
        }
    }

    pub fn sig_func_type(
        &self,
        fn_name: &str,
        sig: &FnSig,
    ) -> Result<(FuncType, RetShape), WasmError> {
        let ret = self.classify_ret(fn_name, &sig.ret)?;
        let mut params = Vec::with_capacity(sig.params.len() + 1);
        for p in &sig.params {
            params.push(self.classify_arg(fn_name, &p.ty, p.mode)?);
        }
        let results = match &ret {
            RetShape::Void => Vec::new(),
            RetShape::Scalar(s) => vec![wasm_val_type(*s)],
            RetShape::Sret(_) => {
                params.push(ValType::I32);
                Vec::new()
            }
        };
        Ok((FuncType { params, results }, ret))
    }

    // @sace-calls slice_shapes
    pub fn emit_artifact(
        &mut self,
        record_decls: &[&RecordDecl],
        choice_decls: &[&ChoiceDecl],
        extern_decls: &[&'a FnSig],
        fn_decls: &[&'a FnDecl],
        start: Instant,
    ) -> Result<WasmArtifact, WasmError> {
        let layouts = build_agg_layouts(&self.units, record_decls, choice_decls)?;
        self.shapes = layouts.shapes;
        self.choices = layouts.choices;
        self.variants = layouts.variants;
        self.shapes.extend(p112::slice_shapes());
        for sig in extern_decls {
            if let Ok((func_type, ret)) = self.extern_sig_func_type(&sig.name, sig) {
                self.extern_fns
                    .insert(sig.name.clone(), ExternDescriptor { sig, func_type, ret });
            }
        }

        let mut types: Vec<FuncType> = Vec::new();
        let mut func_type_indices: Vec<u32> = Vec::with_capacity(fn_decls.len());
        let mut ordered_fns: Vec<FnDescriptor<'a>> = Vec::with_capacity(fn_decls.len());
        let mut seen_exports: BTreeSet<&str> = BTreeSet::new();
        seen_exports.insert("memory");

        for (idx, decl) in fn_decls.iter().enumerate() {
            let name = decl.sig.name.as_str();
            if name == "memory" {
                return Err(WasmError::Lower {
                    function: "memory".to_string(),
                    message: "WASM export name `memory` is reserved for linear memory".to_string(),
                });
            }
            if !seen_exports.insert(name) {
                return Err(WasmError::Lower {
                    function: name.to_string(),
                    message: format!("duplicate WASM export name `{name}`"),
                });
            }
            let (ft, ret) = self.sig_func_type(name, &decl.sig)?;
            func_type_indices.push(intern_func_type(&mut types, ft));
            let desc = FnDescriptor { decl, defined_idx: idx as u32, ret };
            self.fns.insert(decl.sig.name.clone(), desc.clone());
            ordered_fns.push(desc);
        }

        let mut raw_bodies: Vec<RawFuncBody> = Vec::with_capacity(ordered_fns.len());
        let mut used_imports: BTreeSet<String> = BTreeSet::new();
        for desc in &ordered_fns {
            let (raw_body, fn_imports) = lower_wasm_function(self, desc)?;
            used_imports.extend(fn_imports);
            raw_bodies.push(raw_body);
        }

        let mut imports: Vec<ImportFunc> = Vec::with_capacity(used_imports.len());
        let mut import_indices: BTreeMap<String, u32> = BTreeMap::new();
        for sym in &used_imports {
            let ft = rt_import_signature(sym)
                .or_else(|| self.extern_fns.get(sym).map(|e| e.func_type.clone()))
                .ok_or_else(|| WasmError::Module(format!("unknown WASM import `{sym}`")))?;
            let type_idx = intern_func_type(&mut types, ft);
            import_indices.insert(sym.clone(), imports.len() as u32);
            // Namespaced externs import their bare symbol, matching the JIT / AOT / LLVM linkers.
            let name = sym.rsplit("::").next().unwrap_or(sym).to_string();
            imports.push(ImportFunc { module: "env", name, type_idx });
        }
        let import_count = imports.len() as u32;
        let mut bodies: Vec<FuncBody> = Vec::with_capacity(raw_bodies.len());
        for raw in &raw_bodies {
            let code = raw.code.resolve_calls(|target| match target {
                CallTarget::Defined(d) => Ok(import_count + d),
                CallTarget::Import(name) => import_indices
                    .get(name)
                    .copied()
                    .ok_or_else(|| WasmError::Module(format!("unresolved WASM import `{name}`"))),
            })?;
            bodies.push(FuncBody { locals: raw.locals.clone(), code });
        }

        let mut wasm_exports: Vec<(&str, ExportKind, u32)> =
            Vec::with_capacity(ordered_fns.len() + 1);
        let mut exports: Vec<String> = Vec::with_capacity(ordered_fns.len());
        wasm_exports.push(("memory", ExportKind::Memory, 0));
        for desc in &ordered_fns {
            wasm_exports.push((
                desc.decl.sig.name.as_str(),
                ExportKind::Func,
                import_count + desc.defined_idx,
            ));
            exports.push(desc.decl.sig.name.clone());
        }

        let bytes = encode_wasm_module(&types, &imports, &func_type_indices, &wasm_exports, &bodies);
        let js_loader = es_bridge::render_es_bridge(self, &ordered_fns, !imports.is_empty())?;
        Ok(WasmArtifact { bytes, js_loader, compile_micros: start.elapsed().as_micros(), exports })
    }
    pub fn extern_sig_func_type(
        &self,
        fn_name: &str,
        sig: &FnSig,
    ) -> Result<(FuncType, RetShape), WasmError> {
        let ret = self.classify_ret(fn_name, &sig.ret)?;
        let mut params = Vec::with_capacity(sig.params.len() + 1);
        for p in &sig.params {
            let vty = if p.mode != ParamMode::Edit
                && self.lookup_agg(&p.ty).is_none()
                && self.scalar_kind(&p.ty) == Some(WasmScalar::Bool)
            {
                ValType::I32
            } else {
                self.classify_arg(fn_name, &p.ty, p.mode)?
            };
            params.push(vty);
        }
        let results = match &ret {
            RetShape::Void => Vec::new(),
            RetShape::Scalar(WasmScalar::Bool) => vec![ValType::I32],
            RetShape::Scalar(s) => vec![wasm_val_type(*s)],
            RetShape::Sret(_) => {
                params.push(ValType::I32);
                Vec::new()
            }
        };
        Ok((FuncType { params, results }, ret))
    }
}

/// Compile a type-checked SAL [`Module`] directly to a WebAssembly 1.0 binary.
/// Namespaces are resolved and generics monomorphized first (exports keep their qualified
/// `a::b::name`) and `test` items are skipped.
pub fn compile_module_wasm(module: &Module) -> Result<WasmArtifact, WasmError> {
    let start = Instant::now();
    let resolved = crate::mono::monomorphize_module(module).map_err(|e| match e {
        crate::MonoError::Type { symbol, message } | crate::MonoError::Limit { symbol, message } => {
            WasmError::Lower { function: symbol, message: format!("monomorphization: {message}") }
        }
        crate::MonoError::Module(message) => WasmError::Module(format!("monomorphization: {message}")),
    })?;
    let module = &resolved;
    let mut units: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut record_decls: Vec<&RecordDecl> = Vec::new();
    let mut choice_decls: Vec<&ChoiceDecl> = Vec::new();
    let mut extern_decls: Vec<&FnSig> = Vec::new();
    let mut fn_decls: Vec<&FnDecl> = Vec::new();

    // @sace-calls canonical_items
    for item in crate::canonical_items(module) {
        match item {
            Item::Unit(u) => { units.insert(u.name.clone(), u.base.clone()); }
            Item::Record(r) => record_decls.push(r),
            Item::Choice(c) => choice_decls.push(c),
            Item::ExternFn(e) => extern_decls.push(e),
            Item::Fn(f) => fn_decls.push(f),
            Item::Interface(_) | Item::Test(_) => {}
        }
    }

    let mut env = WasmEnv {
        units,
        shapes: BTreeMap::new(),
        choices: BTreeMap::new(),
        variants: BTreeMap::new(),
        fns: BTreeMap::new(),
        extern_fns: BTreeMap::new(),
        module_uses_decimal: wasm_module_uses_decimal(module),
    };
    env.emit_artifact(&record_decls, &choice_decls, &extern_decls, &fn_decls, start)
}

mod contracts;
