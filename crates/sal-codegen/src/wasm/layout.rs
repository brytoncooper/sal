//! WebAssembly 1.0 view of `SAL-MIR` types: scalar storage classes, linear-memory aggregates
//! (records, choices, `Array<T, N>` and scalar `Slice<T>` views, all laid out by `SAL-MIR` in
//! 8-byte slots), signature classification, and the fail-closed rejection of every type that
//! needs the SAL heap runtime (`Own` boxes, typed containers, `StrSlice`, `List`-backed slices,
//! `String`, `Bytes`), which WebAssembly 1.0 builds do not link.

use super::encode::{FuncType, STACK_INIT_BYTES, ValType};
use super::numeric::{WasmScalar, scalar_of, wasm_val_type};
use super::WasmError;
use crate::mir::{MirModule, MirParam, MirType};
use sal_core::ast::ParamMode;

/// How a function hands back its result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum RetShape {
    Void,
    Scalar(WasmScalar),
    /// Aggregate result written through a trailing `i32` pointer parameter.
    Sret,
}

/// SAL spelling of a `SAL-MIR` type for diagnostics (`Int64`, `Array<P, 3>`, `List<Int64>`).
pub(super) fn type_name(ty: &MirType) -> String {
    let list = |args: &[MirType]| args.iter().map(type_name).collect::<Vec<_>>().join(", ");
    match ty {
        MirType::Int(w) => format!("{w:?}"),
        MirType::Record(n) | MirType::Choice(n) => n.clone(),
        MirType::Array(elem, len) => format!("Array<{}, {len}>", type_name(elem)),
        MirType::Own(inner) => format!("Own<{}>", type_name(inner)),
        MirType::Slice(elem) => format!("Slice<{}>", type_name(elem)),
        MirType::Container(family, args) => format!("{family}<{}>", list(args)),
        other => format!("{other:?}"),
    }
}

/// `true` for values that live in linear memory and are passed by address.
pub(super) const fn is_mem(ty: &MirType) -> bool {
    matches!(ty, MirType::Record(_) | MirType::Choice(_) | MirType::Array(..) | MirType::Slice(_))
}

/// `true` if WebAssembly 1.0 can hold values of `ty` (scalars, aggregates of them, scalar slices).
pub(super) fn wasm_supports(mir: &MirModule, ty: &MirType) -> bool {
    match ty {
        MirType::Record(n) => mir.records.get(n).is_some_and(|r| r.fields.iter().all(|f| wasm_supports(mir, &f.ty))),
        MirType::Choice(n) => mir.choices.get(n).is_some_and(|c| {
            c.variants.iter().all(|v| v.fields.iter().all(|f| wasm_supports(mir, &f.ty)))
        }),
        MirType::Array(elem, _) => wasm_supports(mir, elem),
        MirType::Slice(elem) => scalar_of(elem).is_some(),
        other => scalar_of(other).is_some(),
    }
}

/// Why `ty` is unsupported when it needs the SAL heap runtime; empty otherwise.
pub(super) fn heap_note(ty: &MirType) -> &'static str {
    let heap = match ty {
        MirType::Own(_) | MirType::Container(..) | MirType::StrSlice | MirType::Handle => true,
        MirType::Slice(elem) => scalar_of(elem).is_none(),
        _ => false,
    };
    if heap { " (it needs the SAL heap runtime, which WebAssembly 1.0 builds do not link)" } else { "" }
}

fn lower_err(function: &str, message: String) -> WasmError {
    WasmError::Lower { function: function.to_string(), message }
}

// @sace-calls heap_note
/// Result shape of a function returning `ty`.
pub(super) fn classify_ret(mir: &MirModule, fn_name: &str, ty: &MirType) -> Result<RetShape, WasmError> {
    match ty {
        MirType::Unit => Ok(RetShape::Void),
        _ if is_mem(ty) && wasm_supports(mir, ty) => Ok(RetShape::Sret),
        _ => match scalar_of(ty) {
            Some(scalar) => Ok(RetShape::Scalar(scalar)),
            None => Err(lower_err(fn_name, format!("unsupported WASM return type `{}`{}", type_name(ty), heap_note(ty)))),
        },
    }
}

// @sace-calls heap_note
/// WebAssembly value type of one parameter (`edit` scalars and every aggregate are `i32` addresses).
pub(super) fn classify_param(mir: &MirModule, fn_name: &str, ty: &MirType, mode: ParamMode) -> Result<ValType, WasmError> {
    if is_mem(ty) && wasm_supports(mir, ty) {
        return Ok(ValType::I32);
    }
    match scalar_of(ty) {
        Some(_) if mode == ParamMode::Edit => Ok(ValType::I32),
        Some(scalar) => Ok(wasm_val_type(scalar)),
        None => Err(lower_err(fn_name, format!("unsupported WASM parameter type `{}`{}", type_name(ty), heap_note(ty)))),
    }
}

/// Function type and result shape; `extern_abi` passes and returns `Bool` as `i32`.
pub(super) fn func_type(
    mir: &MirModule,
    fn_name: &str,
    params: &[MirParam],
    ret: &MirType,
    extern_abi: bool,
) -> Result<(FuncType, RetShape), WasmError> {
    let shape = classify_ret(mir, fn_name, ret)?;
    let mut tys = Vec::with_capacity(params.len() + 1);
    for p in params {
        let by_value_bool = extern_abi && p.mode != ParamMode::Edit && p.ty == MirType::Bool;
        tys.push(if by_value_bool { ValType::I32 } else { classify_param(mir, fn_name, &p.ty, p.mode)? });
    }
    let results = match &shape {
        RetShape::Void => Vec::new(),
        RetShape::Scalar(WasmScalar::Bool) if extern_abi => vec![ValType::I32],
        RetShape::Scalar(s) => vec![wasm_val_type(*s)],
        RetShape::Sret => {
            tys.push(ValType::I32);
            Vec::new()
        }
    };
    Ok((FuncType { params: tys, results }, shape))
}

/// Every record / choice must hold WebAssembly-representable fields and fit the 64 KiB stack.
pub(super) fn validate_layouts(mir: &MirModule) -> Result<(), WasmError> {
    let limit = STACK_INIT_BYTES.unsigned_abs();
    for (name, rec) in &mir.records {
        if let Some(f) = rec.fields.iter().find(|f| !wasm_supports(mir, &f.ty)) {
            return Err(lower_err(name, format!("unsupported field `{name}.{}` of type `{}`", f.name, type_name(&f.ty))));
        }
        if limit < rec.size {
            return Err(lower_err(name, format!("record `{name}` exceeds WebAssembly stack capacity")));
        }
    }
    for (name, choice) in &mir.choices {
        for v in &choice.variants {
            if let Some(f) = v.fields.iter().find(|f| !wasm_supports(mir, &f.ty)) {
                return Err(lower_err(&v.name, format!("unsupported field `{}.{}` of type `{}`", v.name, f.name, type_name(&f.ty))));
            }
        }
        if limit < choice.size {
            return Err(lower_err(name, format!("choice `{name}` exceeds WebAssembly stack capacity")));
        }
    }
    Ok(())
}
