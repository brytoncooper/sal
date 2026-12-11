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

pub fn emit_c_with_options(module: &Module, opts: CEmitOptions) -> Result<String, EmitError> {
    // @sace-calls prepare_module_for_emit
    let prepared = p111_lower::prepare_module_for_emit(module);
    // @sace-calls canonical_items
    let items = crate::canonical_items(&prepared);
    let ctx = EmitContext::from_module(&items);
    c::emit_with_options(&items, &ctx, opts)
}

pub fn emit_module(module: &Module, target: EmitTarget) -> Result<String, EmitError> {
    // @sace-calls prepare_module_for_emit
    let prepared = p111_lower::prepare_module_for_emit(module);
    // @sace-calls canonical_items
    let items = crate::canonical_items(&prepared);
    let ctx = EmitContext::from_module(&items);
    match target {
        EmitTarget::C => c::emit(&items, &ctx),
        EmitTarget::Rust => rust::emit(&items, &ctx),
        EmitTarget::Swift => swift::emit(&items, &ctx),
        EmitTarget::Kotlin => kotlin::emit(&items, &ctx),
        EmitTarget::Js => js::emit(&items, &ctx),
        EmitTarget::St => st::emit(&items, &ctx),
        EmitTarget::Wgsl => wgsl::emit(&items, &ctx),
    }
}
