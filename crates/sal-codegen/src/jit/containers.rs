//! Phase 1.1.2 intrinsic dispatch (`own` / `unbox`, borrowed views) and typed deterministic
//! containers (`List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, `Pool<T>`) over the 64-bit word
//! runtime ABI: narrow integers are sign / zero-extended on store and truncated on load, floats
//! travel as their IEEE bit patterns, and element types that do not fit one word (records,
//! choices, arrays, `Own` boxes, frame-scoped `Decimal`s, views) fail closed.

use super::lower::FnLowerer;
use super::src_types::{Role, container_args, own_inner, result_role};
use super::{ClifScalar, JitError, JitType, jit_type_of, scalar_of_type_expr};
use cranelift_codegen::ir::Value;
use cranelift_module::Module as ClifModule;
use sal_core::ast::{CallArg, TypeExpr};
use sal_core::builtins::lookup_builtin;
use sal_core::checker::builtin_fn_sig;

/// Operand roles after the container argument (`K` key, `E` element, `I` index / id).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Arg {
    K,
    E,
    I,
}

/// Operand roles (after the container) of every typed container builtin taking operands.
const ARG_ROLES: &[(&str, &[Arg])] = &[
    ("listPush", &[Arg::E]), ("listGet", &[Arg::I]), ("listSet", &[Arg::I, Arg::E]),
    ("mapSet", &[Arg::K, Arg::E]), ("mapGet", &[Arg::K]), ("mapHas", &[Arg::K]), ("mapRemove", &[Arg::K]),
    ("mapKeyAt", &[Arg::I]), ("mapValAt", &[Arg::I]),
    ("setInsert", &[Arg::E]), ("setContains", &[Arg::E]), ("setRemove", &[Arg::E]), ("setGetAt", &[Arg::I]),
    ("queuePush", &[Arg::E]),
    ("poolAlloc", &[Arg::E]), ("poolGet", &[Arg::I]), ("poolSet", &[Arg::I, Arg::E]), ("poolFree", &[Arg::I]),
    ("poolIsLive", &[Arg::I]),
];

/// True when `callee` belongs to container family `family` (`listPush` is a `List` builtin).
fn in_family(callee: &str, family: &str) -> bool {
    let lower = family.to_ascii_lowercase();
    callee.starts_with(&lower)
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// Phase 1.1.2 intrinsics; `Ok(None)` when `callee` is none of them.
    // @sace-calls lower_own
    // @sace-calls lower_typed_container
    // @sace-calls lower_unbox_scalar
    // @sace-calls lower_view_scalar
    pub(crate) fn lower_p112_intrinsic(&mut self, callee: &str, args: &[CallArg]) -> Result<Option<(Value, ClifScalar)>, JitError> {
        Ok(Some(match callee {
            "own" => self.lower_own(args)?,
            "unbox" => self.lower_unbox_scalar(args)?,
            "sliceLength" | "strSliceLength" | "sliceGet" | "strSliceByteAt" | "strSliceEquals" => self.lower_view_scalar(callee, args)?,
            _ => return self.lower_typed_container(callee, args),
        }))
    }

    /// The word scalar a container element / key of type `ty` travels as, or a fail-closed error.
    /// A `keyed` value (map key, set element) must be an integer or `Bool`: the runtime compares
    /// raw words, so `String` / `Bytes` handles and float bit patterns would compare wrongly.
    // @sace-calls base_type
    // @sace-calls own_inner
    fn word_scalar(&self, ty: &TypeExpr, callee: &str, keyed: bool) -> Result<ClifScalar, JitError> {
        let base = self.base_type(ty);
        let rejected = own_inner(&base).is_some()
            || super::slices::is_view_type(&base)
            || matches!(&base, TypeExpr::Named(n) if n == "Decimal");
        match jit_type_of(ty, self.env.units, self.env.records, self.env.choices) {
            JitType::Scalar(s) if keyed && (!matches!(s, ClifScalar::Int(_) | ClifScalar::Bool) || matches!(base, TypeExpr::Generic { .. })) => {
                self.err(format!("`{callee}` keyed by `{ty}`: map keys and set elements must be integers or `Bool` (the runtime compares raw words)"))
            }
            JitType::Scalar(s) if !rejected => Ok(s),
            _ => self.err(format!("`{callee}` on elements of type `{ty}`: they do not fit the 64-bit word container runtime yet")),
        }
    }

    /// A typed container builtin (whose container operand has a `List<T>` ... type); `Ok(None)`
    /// for every other call, including legacy untyped `Int` handles.
    // @sace-calls container_args
    // @sace-calls in_family
    // @sace-calls infer_type
    // @sace-calls result_role
    // @sace-calls rt_checked
    // @sace-calls scalar_to_word
    // @sace-calls word_scalar
    // @sace-calls word_to_scalar
    fn lower_typed_container(&mut self, callee: &str, args: &[CallArg]) -> Result<Option<(Value, ClifScalar)>, JitError> {
        let Some(spec) = lookup_builtin(callee) else { return Ok(None) };
        let Some(container) = args.first().and_then(|a| self.infer_type(&a.expr)).map(|t| self.base_type(&t)) else {
            return Ok(None);
        };
        let Some((family, key, elem)) = container_args(&container) else { return Ok(None) };
        if !in_family(callee, family) {
            return Ok(None);
        }
        let keyed = matches!(family, "Map" | "Set");
        let (key_s, elem_s) = (self.word_scalar(&key, callee, keyed)?, self.word_scalar(&elem, callee, family == "Set")?);
        let roles = ARG_ROLES.iter().find(|(n, _)| *n == callee).map_or(&[][..], |(_, r)| *r);
        let mut words = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            let hint = match idx.checked_sub(1).and_then(|i| roles.get(i)) {
                None if idx == 0 => ClifScalar::Handle,
                Some(Arg::K) => key_s,
                Some(Arg::E) => elem_s,
                _ => ClifScalar::Int(sal_core::numeric::IntWidth::Int64),
            };
            let (val, actual) = self.lower_scalar_expr_hint(&arg.expr, Some(hint))?;
            words.push(self.scalar_to_word(val, actual));
        }
        let raw = self.rt_checked(spec.rt_symbol, &words)?;
        let ret = match result_role(callee) {
            Role::Elem => elem_s,
            Role::Key => key_s,
            Role::Id | Role::Other => builtin_fn_sig(callee).map_or(ClifScalar::Handle, |s| scalar_of_type_expr(&s.ret, self.env.units)),
        };
        Ok(Some((self.word_to_scalar(raw, ret), ret)))
    }
}
