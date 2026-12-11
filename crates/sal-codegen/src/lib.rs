//! Native ARM64 / x86-64 Cranelift JIT + AOT object, LLVM IR release/size objects (via `SAL-MIR`),
//! WebAssembly 1.0 binary, and multi-target emitters for SAL.

pub mod aot;
pub mod emit;
pub mod jit;
pub mod llvm;
pub mod mir;
pub mod mono;
pub mod runtime;
pub mod targets;
pub mod wasm;

pub use aot::{AotArtifact, AotError, compile_module_object};
pub use emit::{EmitError, EmitTarget, emit_module};
pub use jit::{CompiledModule, JitError, compile_module_native};
pub use llvm::{
    LlvmArtifact, LlvmBuildOptions, LlvmError, LlvmOptLevel, compile_module_llvm_object,
    emit_module_llvm_ir,
};
pub use mir::{MirError, MirModule, lower_module_to_mir};
pub use mono::{MonoError, monomorphize_module};
pub use targets::{TARGET_SPECS, TargetCapabilities, TargetId, TargetSpec, TargetTier, target_spec};
pub use wasm::{WasmArtifact, WasmError, compile_module_wasm};

fn canonical_items(module: &sal_core::Module) -> Vec<&sal_core::ast::Item> {
    let mut items: Vec<_> = module.items.iter().collect();
    items.sort_unstable_by_key(|item| (item.name(), item.kind_name()));
    items
}
