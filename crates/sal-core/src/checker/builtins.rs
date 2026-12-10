use super::effects_from;
use crate::ast::{FnSig, Param, ParamMode, Span, TypeExpr};
use crate::builtins::lookup_builtin;

/// Look up the signature and effect set of a core SAL runtime builtin.
pub fn builtin_fn_sig(name: &str) -> Option<FnSig> {
    let spec = lookup_builtin(name)?;
    let span = Span::default();
    Some(FnSig {
        name: spec.name.to_string(),
        params: spec
            .params
            .iter()
            .map(|(p, ty)| Param {
                mode: ParamMode::Read,
                name: (*p).to_string(),
                ty: TypeExpr::named(*ty),
                span,
            })
            .collect(),
        ret: TypeExpr::named(spec.ret),
        effects: effects_from(spec.effects),
        span,
    })
}
