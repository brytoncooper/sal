//! `SAL-MIR`: the structured, typed SAL middle IR, generic monomorphization, and the
//! declarative registry of every SAL compilation target. Pure Rust over `sal-core`: no
//! Cranelift, no emitters, no native backends.

#![forbid(unsafe_code)]

pub mod facts;
pub mod fir;
pub mod mir;
pub mod mono;
pub mod spec;
pub mod targets;

pub use mir::{MirError, MirModule, lower_module_to_mir};
pub use mono::{MonoError, monomorphize_module};
pub use targets::{
    EmitTarget, TARGET_SPECS, TargetCapabilities, TargetId, TargetSpec, TargetTier, target_spec,
};
