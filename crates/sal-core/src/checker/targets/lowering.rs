//! Call classification: which backends lower each runtime, polymorphic and intrinsic builtin,
//! mirroring the fail-closed rejections in `sal-codegen`.

use super::scan::Node;
use super::{CapabilityTier, DEVICE, TargetId, TargetIncompatibilityReason as Why};
use crate::ast::TypeExpr;
use crate::builtins::lookup_builtin;
use crate::checker::SymbolTable;
use crate::checker::generic_calls::poly_builtin_sig;

/// Phase 1.1.1 bit, fixed-array and assertion intrinsics that every backend lowers.
const INTRINSICS: &[&str] =
    &["rotateLeft", "rotateRight", "arrayGet", "arraySet", "arrayLength", "assert", "assertEq"];

/// Every target but Native, the only one that links the SAL heap runtime.
const NOT_NATIVE: &[TargetId] = &[
    TargetId::Wasm, TargetId::C11, TargetId::Rust, TargetId::Swift, TargetId::Kotlin, TargetId::Js,
    TargetId::Wgsl, TargetId::St,
];

/// Whether a backend lowers a runtime builtin.
fn lowers_builtin(target: TargetId, name: &str) -> bool {
    let decimal = name.starts_with("decimal");
    let text = matches!(
        name,
        "stringLength" | "stringEquals" | "stringConcat" | "bytesLength" | "bytesGet"
    );
    // UTF-8 text builtins lowered next to the `Slice<T>` views (`emit/p112_views.rs`).
    let view_text = matches!(name, "stringEquals" | "stringLength" | "stringByteAt");
    match target {
        TargetId::Native => true,
        TargetId::Wasm | TargetId::C11 => decimal,
        TargetId::Rust => decimal || view_text,
        TargetId::Swift | TargetId::Kotlin => decimal || text || view_text,
        TargetId::Js => view_text,
        TargetId::Wgsl | TargetId::St => false,
    }
}

/// Targets that reject a Phase 1.1.2 polymorphic builtin once the module is monomorphized.
///
/// The `Option` / `Result` helpers become `match`es over payload choices, structural `hash`
/// folds 64-bit wrapping words, and `Slice<T>` views need array references: the WGSL and ST
/// subsets lower none of them. `own` / `unbox` and the `StrSlice` builtins need the heap runtime.
fn poly_builtin_rejects(callee: &str) -> &'static [TargetId] {
    match callee {
        "isSome" | "isNone" | "isOk" | "isErr" | "unwrapOr" | "unwrapOrResult" | "okOr"
        | "withContext" | "hash" | "asSlice" | "subSlice" | "sliceGet" | "sliceLength" => DEVICE,
        _ => NOT_NATIVE,
    }
}

/// Whether C11 and WASM can view elements of type `ty` through a `Slice<T>` (non-`Decimal`
/// scalars; nominal units fail closed because their base is not resolved here).
pub(super) fn is_view_scalar(ty: &TypeExpr) -> bool {
    matches!(
        ty,
        TypeExpr::Named(n) if matches!(
            n.as_str(),
            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32"
                | "UInt64" | "Bool" | "Float" | "Float32" | "Float64"
        )
    )
}

impl Node {
    // @sace-calls reject
    // @sace-calls use_variant
    // @sace-calls use_builtin
    // @sace-calls use_effect
    // @sace-calls use_named_type
    // @sace-calls poly_builtin_sig
    // @sace-calls poly_builtin_rejects
    pub(super) fn use_call(&mut self, callee: &str, table: &SymbolTable) {
        if table.records.contains_key(callee) {
            self.types.insert(callee.to_string());
        } else if table.variants_to_choice.contains_key(callee) {
            self.use_variant(callee, table);
        } else if table.functions.contains_key(callee) {
            self.calls.insert(callee.to_string());
        } else if matches!(callee, "Some" | "None" | "Ok" | "Err") {
            let name = if matches!(callee, "Some" | "None") { "Option" } else { "Result" };
            self.reject(DEVICE, &Why::UsesGenericType(name.to_string()));
        } else if let Some(sig) = poly_builtin_sig(callee) {
            for effect in &sig.effects.effects {
                self.use_effect(effect);
            }
            // Structural `hash` folds 64-bit words.
            if callee == "hash" {
                self.use_named_type("UInt64");
            }
            self.reject(poly_builtin_rejects(callee), &Why::UsesBuiltin(callee.to_string()));
        } else if INTRINSICS.contains(&callee) {
            // Lowered by every backend; operand types are checked via their declarations.
        } else if lookup_builtin(callee).is_some() {
            self.use_builtin(callee);
        } else {
            self.calls.insert(callee.to_string());
        }
    }

    // @sace-calls reject
    // @sace-calls raise
    // @sace-calls use_named_type
    // @sace-calls use_effect
    // @sace-calls lowers_builtin
    pub(super) fn use_builtin(&mut self, name: &str) {
        if let Some(spec) = lookup_builtin(name) {
            for effect in spec.effects {
                self.use_effect(effect);
            }
            if spec.ret == "Decimal" || spec.params.iter().any(|(_, ty)| *ty == "Decimal") {
                self.use_named_type("Decimal");
            } else if ["string", "bytes", "list", "map", "pool", "set", "queue"]
                .iter()
                .any(|prefix| name.starts_with(prefix))
            {
                self.raise(CapabilityTier::Alloc);
            }
        }
        let reason = Why::UsesBuiltin(name.to_string());
        for target in TargetId::ALL {
            if !lowers_builtin(target, name) {
                self.reject(&[target], &reason);
            }
        }
    }
}
