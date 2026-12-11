//! Typed deterministic containers (`List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, `Pool<T>`
//! with `Id<T>` handles) over the same runtime builtins as the untyped Phase 0 `Int`
//! handles. A call is typed when its container argument has a container type, or when a
//! constructor gets type arguments (`listNew<Int32>()`) or a container context
//! (`let xs: List<Int32> = listNew()`); every other call keeps the legacy `Int` signature.

use super::FnChecker;
use super::exprs::collect_expr_root_vars;
use super::handles::HANDLE_MUTATORS;
use crate::ast::{CallArg, FnSig, Param, ParamMode, Span, TypeExpr, Visibility};
use crate::builtins::lookup_builtin;
use std::collections::BTreeSet;

/// Role of one parameter or the result in a typed container signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Role {
    /// The container itself.
    C,
    /// Element (`List` / `Set` / `Queue` / `Pool`) or `Map` value.
    E,
    /// `Map` key.
    K,
    /// `Int` index, capacity or count.
    I,
    /// `Bool` result.
    B,
    /// `Id<T>` pool handle.
    Id,
}

use Role::{B, C, E, I, Id, K};

/// `(builtin, container family, parameter roles, result role)`.
const TYPED: &[(&str, &str, &[Role], Role)] = &[
    ("listNew", "List", &[], C), ("listClone", "List", &[C], C), ("listDrop", "List", &[C], B),
    ("listRefCount", "List", &[C], I), ("listPush", "List", &[C, E], I), ("listLength", "List", &[C], I),
    ("listGet", "List", &[C, I], E), ("listSet", "List", &[C, I, E], B),
    ("mapNew", "Map", &[], C), ("mapClone", "Map", &[C], C), ("mapDrop", "Map", &[C], B),
    ("mapRefCount", "Map", &[C], I), ("mapSet", "Map", &[C, K, E], I), ("mapGet", "Map", &[C, K], E),
    ("mapHas", "Map", &[C, K], B), ("mapLength", "Map", &[C], I), ("mapRemove", "Map", &[C, K], B),
    ("mapKeyAt", "Map", &[C, I], K), ("mapValAt", "Map", &[C, I], E),
    ("setNew", "Set", &[], C), ("setClone", "Set", &[C], C), ("setDrop", "Set", &[C], B),
    ("setRefCount", "Set", &[C], I), ("setInsert", "Set", &[C, E], I), ("setContains", "Set", &[C, E], B),
    ("setRemove", "Set", &[C, E], B), ("setLength", "Set", &[C], I), ("setGetAt", "Set", &[C, I], E),
    ("queueNew", "Queue", &[], C), ("queueClone", "Queue", &[C], C), ("queueDrop", "Queue", &[C], B),
    ("queueRefCount", "Queue", &[C], I), ("queuePush", "Queue", &[C, E], I), ("queuePop", "Queue", &[C], E),
    ("queuePeek", "Queue", &[C], E), ("queueLength", "Queue", &[C], I),
    ("poolNew", "Pool", &[], C), ("poolNewBounded", "Pool", &[I], C), ("poolAlloc", "Pool", &[C, E], Id),
    ("poolGet", "Pool", &[C, Id], E), ("poolSet", "Pool", &[C, Id, E], B), ("poolFree", "Pool", &[C, Id], B),
    ("poolIsLive", "Pool", &[C, Id], B), ("poolLength", "Pool", &[C], I), ("poolCapacity", "Pool", &[C], I),
];

fn typed_entry(name: &str) -> Option<(&'static str, &'static [Role], Role)> {
    TYPED.iter().find(|(n, ..)| *n == name).map(|&(_, family, roles, ret)| (family, roles, ret))
}

/// The concrete type a role denotes for container type `container`.
fn role_type(role: Role, container: &TypeExpr) -> TypeExpr {
    let args = match container {
        TypeExpr::Generic { args, .. } => args.as_slice(),
        _ => &[],
    };
    let (key, elem) = match args {
        [k, v] => (k.clone(), v.clone()),
        [t] => (t.clone(), t.clone()),
        _ => (TypeExpr::named("Int"), TypeExpr::named("Int")),
    };
    match role {
        C => container.clone(),
        E => elem,
        K => key,
        I => TypeExpr::named("Int"),
        B => TypeExpr::named("Bool"),
        Id => TypeExpr::Generic { name: "Id".to_string(), args: vec![elem] },
    }
}

impl<'a> FnChecker<'a> {
    /// The typed container a call operates on, if it is a typed call at all.
    // @sace-calls probe_type
    fn typed_container(
        &mut self,
        family: &str,
        roles: &[Role],
        type_args: &[TypeExpr],
        args: &[CallArg],
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        if roles.first() == Some(&C) {
            let ty = self.probe_type(&args.first()?.expr)?;
            return matches!(&ty, TypeExpr::Generic { name, .. } if name == family).then_some(ty);
        }
        if !type_args.is_empty() {
            return Some(TypeExpr::Generic { name: family.to_string(), args: type_args.to_vec() });
        }
        match expected {
            Some(ty @ TypeExpr::Generic { name, .. }) if name == family => Some(ty.clone()),
            _ => None,
        }
    }

    /// Typed container builtins; `None` for a legacy untyped `Int`-handle call.
    // @sace-calls typed_entry
    // @sace-calls typed_container
    // @sace-calls role_type
    // @sace-calls check_not_borrowed
    // @sace-calls collect_expr_root_vars
    pub(super) fn check_container_call(
        &mut self,
        callee: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        expected: Option<&TypeExpr>,
    ) -> Option<Option<TypeExpr>> {
        let (family, roles, ret) = typed_entry(callee)?;
        let container = self.typed_container(family, roles, type_args, args, expected)?;
        if !type_args.is_empty() && roles.first() == Some(&C) {
            self.push(span, format!("only container constructors take type arguments, not `{callee}`"), None);
        }
        if !self.table.is_valid_type(&container) {
            self.push(span, format!("invalid container type `{container}` for `{callee}`"), None);
            return Some(None);
        }
        if let Some(why) = self.table.type_wf_violation(&container) {
            self.push(span, why, None);
            return Some(None);
        }
        // Every variable the container operand may evaluate to (`if c xs else ys end`,
        // `xs as List<Int>`) must be free of live slices before it is mutated or dropped.
        if HANDLE_MUTATORS.contains(&callee)
            && let Some(first) = args.first()
        {
            let mut roots = BTreeSet::new();
            collect_expr_root_vars(&first.expr, &mut roots);
            for root in &roots {
                self.check_not_borrowed(root, span, "mutate");
            }
        }
        let spec = lookup_builtin(callee)?;
        let sig = FnSig {
            name: callee.to_string(),
            type_params: Vec::new(),
            params: roles
                .iter()
                .zip(spec.params)
                .map(|(&role, (name, _))| Param {
                    mode: ParamMode::Read,
                    name: (*name).to_string(),
                    ty: role_type(role, &container),
                    span,
                })
                .collect(),
            ret: role_type(ret, &container),
            effects: super::effects_from(spec.effects),
            namespace: Vec::new(),
            visibility: Visibility::Public,
            span,
        };
        Some(self.check_call_against_sig(&sig, args, span, None))
    }
}
