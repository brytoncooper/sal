//! Single declarative registry of all 10 SAL compilation targets and their capabilities.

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

/// Canonical identifier for every SAL execution or source-emission target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetId {
    Jit,
    Aot,
    Wasm,
    C,
    Rust,
    Swift,
    Kotlin,
    Js,
    St,
    Wgsl,
}

/// Target support tier matching SAL's multi-target contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetTier {
    /// Full language / Tier 1 core targets (Native, WASM, C11, Rust).
    Tier1,
    /// Managed / platform host bindings (Swift 6, Kotlin/JVM, JS).
    Host,
    /// Verified zero-heap device subsets (WebGPU WGSL, IEC 61131-3 ST).
    Device,
}

/// Static capability flags aligned with `sal_core::analyze_module_targets` and backend lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetCapabilities {
    pub supports_heap: bool,
    pub supports_decimal: bool,
    pub supports_f64: bool,
    pub supports_ffi: bool,
}

/// Declarative metadata for one SAL compilation target.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetSpec {
    pub id: TargetId,
    pub name: &'static str,
    pub aliases: &'static [&'static str],
    pub extension: &'static str,
    pub tier: TargetTier,
    pub emit_target: Option<EmitTarget>,
    pub caps: TargetCapabilities,
}

const FULL_CAPS: TargetCapabilities = TargetCapabilities {
    supports_heap: true,
    supports_decimal: true,
    supports_f64: true,
    supports_ffi: true,
};

const NO_FFI_CAPS: TargetCapabilities = TargetCapabilities {
    supports_heap: true,
    supports_decimal: true,
    supports_f64: true,
    supports_ffi: false,
};

/// WASM lowers aggregates in linear memory and imports `extern` functions, but rejects heap types.
const WASM_CAPS: TargetCapabilities = TargetCapabilities {
    supports_heap: false,
    supports_decimal: true,
    supports_f64: true,
    supports_ffi: true,
};

const ST_CAPS: TargetCapabilities = TargetCapabilities {
    supports_heap: false,
    supports_decimal: false,
    supports_f64: true,
    supports_ffi: false,
};

const WGSL_CAPS: TargetCapabilities = TargetCapabilities {
    supports_heap: false,
    supports_decimal: false,
    supports_f64: false,
    supports_ffi: false,
};

/// All 10 SAL targets in canonical order.
pub const TARGET_SPECS: &[TargetSpec] = &[
    TargetSpec {
        id: TargetId::Jit, name: "jit", aliases: &["jit"], extension: "",
        tier: TargetTier::Tier1, emit_target: None, caps: FULL_CAPS,
    },
    TargetSpec {
        id: TargetId::Aot, name: "native", aliases: &["native", "aot"], extension: "o",
        tier: TargetTier::Tier1, emit_target: None, caps: FULL_CAPS,
    },
    TargetSpec {
        id: TargetId::Wasm, name: "wasm", aliases: &["wasm", "wasm32"], extension: "wasm",
        tier: TargetTier::Tier1, emit_target: None, caps: WASM_CAPS,
    },
    TargetSpec {
        id: TargetId::C, name: "c", aliases: &["c", "c11"], extension: "c",
        tier: TargetTier::Tier1, emit_target: Some(EmitTarget::C), caps: FULL_CAPS,
    },
    TargetSpec {
        id: TargetId::Rust, name: "rust", aliases: &["rs", "rust"], extension: "rs",
        tier: TargetTier::Tier1, emit_target: Some(EmitTarget::Rust), caps: NO_FFI_CAPS,
    },
    TargetSpec {
        id: TargetId::Swift, name: "swift", aliases: &["swift"], extension: "swift",
        tier: TargetTier::Host, emit_target: Some(EmitTarget::Swift), caps: FULL_CAPS,
    },
    TargetSpec {
        id: TargetId::Kotlin, name: "kotlin", aliases: &["kt", "kotlin"], extension: "kt",
        tier: TargetTier::Host, emit_target: Some(EmitTarget::Kotlin), caps: FULL_CAPS,
    },
    TargetSpec {
        id: TargetId::Js, name: "js", aliases: &["js", "ts", "javascript"], extension: "mjs",
        tier: TargetTier::Host, emit_target: Some(EmitTarget::Js), caps: NO_FFI_CAPS,
    },
    TargetSpec {
        id: TargetId::St, name: "st", aliases: &["st", "plc", "iec"], extension: "st",
        tier: TargetTier::Device, emit_target: Some(EmitTarget::St), caps: ST_CAPS,
    },
    TargetSpec {
        id: TargetId::Wgsl, name: "wgsl", aliases: &["wgsl"], extension: "wgsl",
        tier: TargetTier::Device, emit_target: Some(EmitTarget::Wgsl), caps: WGSL_CAPS,
    },
];

/// Look up a source-emission target by canonical name or CLI alias.
#[must_use]
pub fn parse_emit_target(raw: &str) -> Option<EmitTarget> {
    let lower = raw.to_ascii_lowercase();
    TARGET_SPECS
        .iter()
        .find(|spec| spec.emit_target.is_some() && spec.aliases.contains(&lower.as_str()))
        .and_then(|spec| spec.emit_target)
}

/// Look up target metadata by [`TargetId`].
#[must_use]
pub fn target_spec(id: TargetId) -> Option<&'static TargetSpec> {
    TARGET_SPECS.iter().find(|spec| spec.id == id)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn target_specs_are_complete_and_aliases_unique() {
        let mut names = BTreeSet::new();
        let mut aliases = BTreeSet::new();
        for spec in TARGET_SPECS {
            assert!(names.insert(spec.name), "duplicate target `{}`", spec.name);
            assert_eq!(target_spec(spec.id), Some(spec));
            for &alias in spec.aliases {
                assert!(aliases.insert(alias), "duplicate alias `{alias}`");
                if let Some(et) = spec.emit_target {
                    assert_eq!(parse_emit_target(alias), Some(et));
                }
            }
        }
        assert_eq!(TARGET_SPECS.len(), 10);
    }

    #[test]
    fn target_capabilities_match_backend_lowering() {
        let caps_of = |id| target_spec(id).map(|spec| spec.caps);
        assert_eq!(caps_of(TargetId::Wasm), Some(WASM_CAPS));
        assert_eq!(
            caps_of(TargetId::Wasm).map(|c| (c.supports_heap, c.supports_ffi)),
            Some((false, true))
        );
        assert_eq!(caps_of(TargetId::Rust), Some(NO_FFI_CAPS));
        assert_eq!(caps_of(TargetId::Js), Some(NO_FFI_CAPS));
        assert_eq!(caps_of(TargetId::Swift), Some(FULL_CAPS));
        assert_eq!(caps_of(TargetId::Kotlin), Some(FULL_CAPS));
        assert_eq!(caps_of(TargetId::St), Some(ST_CAPS));
        assert_eq!(caps_of(TargetId::Wgsl), Some(WGSL_CAPS));
    }
}
