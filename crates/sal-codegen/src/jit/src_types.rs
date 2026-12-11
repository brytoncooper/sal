//! Best-effort source-type inference over monomorphized SAL for the Cranelift lowering of the
//! Phase 1.1.2 surface: `Own<T>` boxes, typed containers (`List<T>`, `Map<K, V>`, `Set<T>`,
//! `Queue<T>`, `Pool<T>`) and borrowed `Slice<T>` / `StrSlice` views need the concrete element
//! type a value carries, which the scalar / aggregate kinds of the lowering do not record.

use super::lower::FnLowerer;
use super::unwrap_unit_type;
use cranelift_module::Module as ClifModule;
use sal_core::ast::{BinOp, Expr, MatchArm, Pattern, Stmt, TypeExpr, UnaryOp};
use sal_core::checker::builtin_fn_sig;

/// Result role of a typed container builtin: element / map value, map key, or `Id<T>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Role {
    Elem,
    Key,
    Id,
    Other,
}

/// `(builtin, result role)` for every typed container builtin whose result depends on the
/// container's type arguments (everything else keeps its legacy `Int` / `Bool` signature).
const ROLE_RESULTS: &[(&str, Role)] = &[
    ("listGet", Role::Elem), ("mapGet", Role::Elem), ("mapValAt", Role::Elem), ("mapKeyAt", Role::Key),
    ("setGetAt", Role::Elem), ("queuePop", Role::Elem), ("queuePeek", Role::Elem), ("poolGet", Role::Elem),
    ("poolAlloc", Role::Id),
];

/// Builtins returning their container (constructors and clones).
const CONTAINER_RESULTS: &[&str] = &[
    "listNew", "listClone", "mapNew", "mapClone", "setNew", "setClone", "queueNew", "queueClone", "poolNew",
    "poolNewBounded", "poolClone",
];

/// The result role of container builtin `callee` (`Role::Other` when it has a fixed type).
pub(crate) fn result_role(callee: &str) -> Role {
    ROLE_RESULTS.iter().find(|(n, _)| *n == callee).map_or(Role::Other, |&(_, r)| r)
}

/// `(key, element)` type arguments of a typed container (`List<T>` has `T` for both).
pub(crate) fn container_args(ty: &TypeExpr) -> Option<(&str, TypeExpr, TypeExpr)> {
    match ty {
        TypeExpr::Generic { name, args } if matches!(name.as_str(), "List" | "Set" | "Queue" | "Pool") && args.len() == 1 => {
            Some((name.as_str(), args[0].clone(), args[0].clone()))
        }
        TypeExpr::Generic { name, args } if name == "Map" && args.len() == 2 => Some((name.as_str(), args[0].clone(), args[1].clone())),
        _ => None,
    }
}

/// The payload type of `Own<T>`.
pub(crate) fn own_inner(ty: &TypeExpr) -> Option<&TypeExpr> {
    match ty {
        TypeExpr::Generic { name, args } if name == "Own" && args.len() == 1 => args.first(),
        _ => None,
    }
}

/// The element type of `Slice<T>`.
pub(crate) fn slice_elem(ty: &TypeExpr) -> Option<&TypeExpr> {
    match ty {
        TypeExpr::Generic { name, args } if name == "Slice" && args.len() == 1 => args.first(),
        _ => None,
    }
}

/// The container family a `<family>New` constructor builds (`mapNew` builds a `Map`).
fn new_family(callee: &str) -> Option<&'static str> {
    Some(match callee {
        "listNew" => "List",
        "mapNew" => "Map",
        "setNew" => "Set",
        "queueNew" => "Queue",
        "poolNew" | "poolNewBounded" => "Pool",
        _ => return None,
    })
}

fn named(name: &str) -> TypeExpr {
    TypeExpr::named(name)
}

/// Branch-local bindings, innermost last, that shadow the enclosing locals while a branch tail
/// is typed: `let`s of the branch body and `match` payload bindings (`None` = unknown type).
type Scope = [(String, Option<TypeExpr>)];

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// Records (or, for an unknown type, forgets) the source type of local `name`.
    pub fn note_local_type(&mut self, name: &str, ty: Option<TypeExpr>) {
        match ty {
            Some(ty) => {
                self.local_types.insert(name.to_string(), ty);
            }
            None => {
                self.local_types.remove(name);
            }
        }
    }

    /// `ty` with nominal units and `Secret` wrappers removed.
    pub fn base_type(&self, ty: &TypeExpr) -> TypeExpr {
        unwrap_unit_type(ty, self.env.units).clone()
    }

    /// The source type of `expr`, when it can be determined without lowering it.
    // @sace-calls infer_type_in
    pub fn infer_type(&self, expr: &Expr) -> Option<TypeExpr> {
        self.infer_type_in(expr, &[])
    }

    /// [`Self::infer_type`] with the branch-local bindings of `scope` in front of the locals.
    // @sace-calls arm_tail_type
    // @sace-calls base_type
    // @sace-calls builtin_fn_sig
    // @sace-calls container_args
    // @sace-calls new_family
    // @sace-calls own_inner
    // @sace-calls result_role
    // @sace-calls slice_elem
    // @sace-calls tail_type
    fn infer_type_in(&self, expr: &Expr, scope: &Scope) -> Option<TypeExpr> {
        let infer = |e: &Expr| self.infer_type_in(e, scope);
        Some(match expr {
            Expr::IntLit(..) => named("Int"),
            Expr::FloatLit(..) => named("Float"),
            Expr::BoolLit(..) => named("Bool"),
            Expr::StrLit(..) => named("String"),
            Expr::Var(name, _) => match (scope.iter().rev().find(|(n, _)| n == name), self.local_types.get(name)) {
                (Some((_, ty)), _) => ty.clone()?,
                (None, Some(ty)) => ty.clone(),
                (None, None) => named(&self.env.variants.get(name)?.0),
            },
            Expr::UnitWrap { unit, .. } => named(unit),
            Expr::Cast { ty, .. } => ty.clone(),
            Expr::Unary { op: UnaryOp::Not, .. } => named("Bool"),
            Expr::Unary { expr, .. } | Expr::Old { expr, .. } | Expr::Try { expr, .. } => infer(expr)?,
            Expr::Binary { op, lhs, rhs, .. } => match op {
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => named("Bool"),
                _ => infer(lhs).or_else(|| infer(rhs))?,
            },
            Expr::FieldAccess { base, field, .. } => {
                let TypeExpr::Named(rec) = self.base_type(&infer(base)?) else { return None };
                self.env.record_decls.get(&rec)?.fields.iter().find(|f| f.name == *field)?.ty.clone()
            }
            Expr::Call { callee, args, type_args, .. } => {
                let first = || args.first().and_then(|a| infer(&a.expr));
                if let Some(sig) = self.env.fn_sigs.get(callee) {
                    return Some(sig.ret.clone());
                }
                if self.env.record_decls.contains_key(callee) {
                    return Some(named(callee));
                }
                if let Some((choice, _)) = self.env.variants.get(callee) {
                    return Some(named(choice));
                }
                match callee.as_str() {
                    "own" => TypeExpr::Generic { name: "Own".into(), args: vec![first()?] },
                    "unbox" => own_inner(&self.base_type(&first()?))?.clone(),
                    "asSlice" => match self.base_type(&first()?) {
                        TypeExpr::Array { elem, .. } => TypeExpr::Generic { name: "Slice".into(), args: vec![*elem] },
                        TypeExpr::Generic { name, args } if name == "List" && args.len() == 1 => {
                            TypeExpr::Generic { name: "Slice".into(), args }
                        }
                        _ => return None,
                    },
                    "subSlice" => first()?,
                    "sliceGet" => slice_elem(&self.base_type(&first()?))?.clone(),
                    "asStrSlice" | "strSubSlice" => named("StrSlice"),
                    "arrayGet" => match self.base_type(&first()?) {
                        TypeExpr::Array { elem, .. } => *elem,
                        _ => return None,
                    },
                    "rotateLeft" | "rotateRight" => first()?,
                    _ if CONTAINER_RESULTS.contains(&callee.as_str()) => match (first(), new_family(callee)) {
                        (Some(ty), _) if container_args(&self.base_type(&ty)).is_some() => ty,
                        (_, Some(family)) if !type_args.is_empty() => {
                            TypeExpr::Generic { name: family.into(), args: type_args.clone() }
                        }
                        _ => builtin_fn_sig(callee)?.ret,
                    },
                    _ => {
                        let typed = first().and_then(|ty| container_args(&self.base_type(&ty)).map(|(_, k, e)| (k, e)));
                        match (result_role(callee), typed) {
                            (Role::Elem, Some((_, elem))) => elem,
                            (Role::Key, Some((key, _))) => key,
                            (Role::Id, Some((_, elem))) => TypeExpr::Generic { name: "Id".into(), args: vec![elem] },
                            _ => builtin_fn_sig(callee)?.ret,
                        }
                    }
                }
            }
            Expr::If { then_body, else_body, .. } => self.tail_type(then_body, scope).or_else(|| self.tail_type(else_body, scope))?,
            Expr::Match { scrutinee, arms, .. } => {
                let choice = infer(scrutinee).map(|t| self.base_type(&t));
                arms.iter().find_map(|arm| self.arm_tail_type(choice.as_ref(), arm, scope))?
            }
            Expr::ArrayLit { elements, .. } => {
                let elem = elements.first().and_then(infer).unwrap_or_else(|| named("Int"));
                TypeExpr::Array { elem: Box::new(elem), size: elements.len() }
            }
            Expr::MethodCall { .. } => return None,
        })
    }

    /// Type of a branch body's trailing value. The body's own `let`s (in order) shadow `scope`
    /// and the enclosing locals, so `let a = own(1)  a` types as `Own<Int>` even when an outer
    /// `a` has another type (mirrors the WebAssembly `branch_tail_type`).
    // @sace-calls infer_type_in
    fn tail_type(&self, body: &[Stmt], scope: &Scope) -> Option<TypeExpr> {
        let (Stmt::Expr { expr, .. }, init) = body.split_last()? else { return None };
        let mut inner = scope.to_vec();
        for stmt in init {
            if let Stmt::Let { name, ty, value, .. } = stmt {
                let bound = ty.clone().or_else(|| self.infer_type_in(value, &inner));
                inner.push((name.clone(), bound));
            }
        }
        self.infer_type_in(expr, &inner)
    }

    /// Tail type of `match` arm `arm` over a scrutinee of type `choice`, with the arm's payload
    /// bindings typed by the variant's declared fields.
    // @sace-calls tail_type
    fn arm_tail_type(&self, choice: Option<&TypeExpr>, arm: &MatchArm, scope: &Scope) -> Option<TypeExpr> {
        let mut inner = scope.to_vec();
        if let Pattern::Variant { name, bindings } = &arm.pattern {
            let fields = match choice {
                Some(TypeExpr::Named(c)) => self.env.choice_decls.get(c).and_then(|d| d.variants.iter().find(|v| v.name == *name)),
                _ => None,
            }
            .map(|v| v.fields.as_slice())
            .unwrap_or_default();
            inner.extend(bindings.iter().enumerate().map(|(i, b)| (b.clone(), fields.get(i).map(|f| f.ty.clone()))));
        }
        self.tail_type(&arm.body, &inner)
    }
}
