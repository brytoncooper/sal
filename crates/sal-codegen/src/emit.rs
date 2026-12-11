mod c;
mod common;
pub(crate) mod contracts;
mod js;
mod kotlin;
mod order;
mod p111_branch;
mod p111_contract;
mod p111_lower;
mod p111_stmt;
mod p111_walk;
mod p112;
mod p112_views;
mod rust;
mod st;
mod swift;
mod wgsl;

pub use c::CEmitOptions;

use common::{
    CastKind, EmitContext, check_call_aliasing, check_choice_no_payload,
    choice_has_payload, classify_cast, const_int_literal, escape_quoted_str, format_f32_lit, module_uses_decimal,
    parse_decimal_lit, resolve_ctor_field, try_parse_decimal_expr, unsupported,
};
use sal_core::ast::Module;
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmitTarget {
    /// Zero-alloc C11 + C header (runs on ARM64, x86-64, RISC-V, ESP32, STM32, Linux, Windows, macOS).
    C,
    /// Zero-lifetime idiomatic Rust (MVS maps to lifetime-free `&T` / `&mut T` / `T`).
    Rust,
    /// Idiomatic Swift 6 host bindings / source (`struct`, `enum`, `inout`, `borrowing`).
    Swift,
    /// Idiomatic Kotlin host bindings / source (`data class`, `sealed interface`).
    Kotlin,
    /// Browser ES2022 JS + TypeScript `.d.ts` style clean output.
    Js,
    /// IEC 61131-3 Structured Text (`ST` / Siemens `SCL`) for industrial PLCs.
    St,
    /// WebGPU Shading Language (WGSL) GPU compute subset (pure, acyclic, 32-bit, zero-alloc).
    Wgsl,
}

impl EmitTarget {
    pub fn parse(s: &str) -> Option<Self> {
        crate::targets::parse_emit_target(s)
    }
}

/// Fail-closed error returned when a SAL module uses a construct a target emitter cannot soundly lower.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EmitError {
    Unsupported {
        target: &'static str,
        construct: String,
    },
}

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported { target, construct } => {
                write!(f, "target `{target}` does not support `{construct}`")
            }
        }
    }
}

impl std::error::Error for EmitError {}

/// The monomorphized, branch-lowered module every emitter consumes; monomorphization
/// failures become a fail-closed [`EmitError::Unsupported`] naming `target`.
// @sace-calls prepare_module_for_emit
// @sace-calls unsupported
fn prepare(module: &Module, target: &'static str) -> Result<Module, EmitError> {
    p111_lower::prepare_module_for_emit(module).map_err(|e| unsupported(target, e.to_string()))
}

// @sace-calls attach_hash_helpers
// @sace-calls gate
// @sace-calls strip_hash_externs
pub fn emit_c_with_options(module: &Module, opts: CEmitOptions) -> Result<String, EmitError> {
    // @sace-calls prepare
    let prepared = prepare(module, "c")?;
    // @sace-calls canonical_items
    let all = crate::canonical_items(&prepared);
    p112::gate(&all, "c")?;
    let ctx = EmitContext::from_module(&all);
    let (items, uses_hash) = p112::strip_hash_externs(&all);
    let header = opts.emit_header;
    let code = c::emit_with_options(&items, &ctx, opts)?;
    Ok(p112::attach_hash_helpers("c", code, p112::HashUse { mix: uses_hash.mix && !header, ..uses_hash }))
}

// @sace-calls attach_hash_helpers
// @sace-calls gate
// @sace-calls strip_hash_externs
// @sace-calls attach_view_helpers
// @sace-calls uses_views
pub fn emit_module(module: &Module, target: EmitTarget) -> Result<String, EmitError> {
    let name = match target {
        EmitTarget::C => "c",
        EmitTarget::Rust => "rust",
        EmitTarget::Swift => "swift",
        EmitTarget::Kotlin => "kotlin",
        EmitTarget::Js => "js",
        EmitTarget::St => "st",
        EmitTarget::Wgsl => "wgsl",
    };
    // @sace-calls prepare
    let prepared = prepare(module, name)?;
    // @sace-calls canonical_items
    let all = crate::canonical_items(&prepared);
    p112::gate(&all, name)?;
    let ctx = EmitContext::from_module(&all);
    let (items, uses_hash) = p112::strip_hash_externs(&all);
    let code = match target {
        EmitTarget::C => c::emit(&items, &ctx),
        EmitTarget::Rust => rust::emit(&items, &ctx),
        EmitTarget::Swift => swift::emit(&items, &ctx),
        EmitTarget::Kotlin => kotlin::emit(&items, &ctx),
        EmitTarget::Js => js::emit(&items, &ctx),
        EmitTarget::St => st::emit(&items, &ctx),
        EmitTarget::Wgsl => wgsl::emit(&items, &ctx),
    }?;
    let code = p112_views::attach_view_helpers(name, code, p112_views::uses_views(&items));
    Ok(p112::attach_hash_helpers(name, code, uses_hash))
}
