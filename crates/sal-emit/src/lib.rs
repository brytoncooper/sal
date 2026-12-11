//! Multi-target SAL source emitters over `SAL-MIR`: C11 (+ public header), idiomatic Rust,
//! Swift 6, Kotlin, browser ES2022 JS, IEC 61131-3 Structured Text, and WebGPU WGSL. Pure Rust
//! over `sal-core` + `sal-mir`: no Cranelift, no native backends.

#![forbid(unsafe_code)]

pub mod emit;

pub use emit::{CEmitOptions, EmitError, EmitTarget, emit_c_with_options, emit_module};
