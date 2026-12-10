//! Native ARM64 / x86-64 Cranelift JIT + AOT object, WebAssembly 1.0 binary, and multi-target emitters for SAL.

pub mod aot;
pub mod emit;
pub mod jit;
pub mod runtime;
pub mod targets;
pub mod wasm;

pub use aot::{AotArtifact, AotError, compile_module_object};
pub use emit::{EmitError, EmitTarget, emit_module};
pub use jit::{CompiledModule, JitError, compile_module_native};
pub use targets::{TARGET_SPECS, TargetCapabilities, TargetId, TargetSpec, TargetTier, target_spec};
pub use wasm::{WasmArtifact, WasmError, compile_module_wasm};

fn canonical_items(module: &sal_core::Module) -> Vec<&sal_core::ast::Item> {
    let mut items: Vec<_> = module.items.iter().collect();
    items.sort_unstable_by_key(|item| (item.name(), item.kind_name()));
    items
}
