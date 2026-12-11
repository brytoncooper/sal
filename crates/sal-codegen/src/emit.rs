mod c;
mod common;
mod js;
mod kotlin;
mod mir_common;
mod order;
mod p111_walk;
mod p112;
mod p112_views;
mod rust;
mod st;
mod swift;
mod wgsl;

pub use c::CEmitOptions;

use common::{check_call_aliasing, check_choice_no_payload, escape_quoted_str, unsupported};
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

/// Emit `module` as C11 source, or as its public header when `opts.emit_header` is set.
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct C11 cannot soundly lower.
// @sace-calls emit_c_from_module
pub fn emit_c_with_options(module: &Module, opts: CEmitOptions) -> Result<String, EmitError> {
    c::emit_c_from_module(module, opts)
}

/// Emit `module` for `target`; every target owns its whole pipeline in `emit/<target>*.rs`.
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct `target` cannot soundly lower.
// @sace-calls emit_c_from_module
// @sace-calls emit_rust_from_module
// @sace-calls emit_swift_from_module
// @sace-calls emit_kotlin_from_module
// @sace-calls emit_js_from_module
// @sace-calls emit_st_from_module
// @sace-calls emit_wgsl_from_module
pub fn emit_module(module: &Module, target: EmitTarget) -> Result<String, EmitError> {
    match target {
        EmitTarget::C => c::emit_c_from_module(module, CEmitOptions::default()),
        EmitTarget::Rust => rust::emit_rust_from_module(module),
        EmitTarget::Swift => swift::emit_swift_from_module(module),
        EmitTarget::Kotlin => kotlin::emit_kotlin_from_module(module),
        EmitTarget::Js => js::emit_js_from_module(module),
        EmitTarget::St => st::emit_st_from_module(module),
        EmitTarget::Wgsl => wgsl::emit_wgsl_from_module(module),
    }
}
