use super::builtins::check_builtin_variant_call;
use super::{FnChecker, table};
use crate::ast::{CallArg, Expr, Field, FnSig, Param, ParamMode, Span, TypeExpr};
use std::collections::BTreeSet;

#[derive(Default)]
struct CallAliasTracker {
    edit_roots: BTreeSet<String>,
    all_roots: BTreeSet<String>,
    moved_vars: Vec<String>,
}

impl<'a> FnChecker<'a> {
    fn check_call_effects(&mut self, sig: &FnSig, span: Span) {
        if !sig.effects.is_subset_of(&self.sig.effects) {
            let missing: Vec<&String> = sig
                .effects
                .effects
                .difference(&self.sig.effects.effects)
                .collect();
            self.push(
                span,
                format!(
                    "effect violation: `{}` (effects {}) cannot call `{}` (effects {}); missing {:?}",
                    self.sig.name, self.sig.effects, sig.name, sig.effects, missing
                ),
                Some(format!(
                    "add missing effect(s) to `{}` or refactor to a pure helper",
                    self.sig.name
                )),
            );
        }
    }

    fn check_call_arg_value(&mut self, sig: &FnSig, arg: &CallArg, param: &Param) {
        if arg.mode != param.mode {
            self.push(
                arg.span,
                format!(
                    "argument for `{}` expects mode `{}`, got `{}`",
                    param.name, param.mode, arg.mode
                ),
                Some(format!("pass argument with `{}` mode", param.mode)),
            );
        }
        if self.in_contract && (arg.mode == ParamMode::Take || param.mode == ParamMode::Take) {
            self.push(
                arg.span,
                "cannot move (`take`) a value inside a `requires`/`ensures` contract clause",
                None,
            );
        }
        let arg_ty = match (&arg.mode, &arg.expr) {
            (ParamMode::Take, Expr::Var(vname, vspan)) => {
                self.check_var(vname, *vspan, true, Some(&param.ty))
            }
            _ => self.check_expr_expected(&arg.expr, Some(&param.ty)),
        };
        if let Some(actual) = &arg_ty {
            if !self.table.types_equal(actual, &param.ty) {
                self.push(
                    arg.span,
                    format!(
                        "argument `{}` to `{}` expects `{}`, got `{actual}`",
                        param.name, sig.name, param.ty
                    ),
                    None,
                );
            }
            if table::contains_secret(self.table, actual)
                && sig
                    .effects
                    .contains_any(&["log", "net", "io", "ffi", "hw"])
            {
                self.push(
                    arg.span,
                    format!(
                        "information-flow violation: cannot pass `{actual}` into `{}` with effects {}",
                        sig.name, sig.effects
                    ),
                    Some(
                        "redact or authorize the secret before passing to an I/O sink".to_string(),
                    ),
                );
            }
        }
    }

    fn check_call_arg_aliasing(
        &mut self,
        sig_name: &str,
        arg: &CallArg,
        param: &Param,
        tracker: &mut CallAliasTracker,
    ) {
        if let Some(root) = arg.expr.root_var() {
            let root_s = root.to_string();
            match param.mode {
                ParamMode::Edit => {
                    if let Some(b) = self.locals.get(root)
                        && !b.mutable
                    {
                        self.push(
                            arg.span,
                            format!("cannot pass immutable binding `{root}` as `edit`"),
                            Some(format!("declare `{root}` as `let mut` or `edit`")),
                        );
                    }
                    if tracker.all_roots.contains(&root_s)
                        || !tracker.edit_roots.insert(root_s.clone())
                    {
                        self.push(
                            arg.span,
                            format!(
                                "MVS aliasing violation: `{root}` cannot be passed as `edit` while also accessed in the same call to `{sig_name}`"
                            ),
                            None,
                        );
                    }
                    tracker.all_roots.insert(root_s);
                }
                ParamMode::Take => {
                    if tracker.edit_roots.contains(&root_s) || tracker.all_roots.contains(&root_s) {
                        self.push(
                            arg.span,
                            format!(
                                "MVS aliasing violation: `{root}` cannot be moved via `take` while also accessed in the same call"
                            ),
                            None,
                        );
                    }
                    tracker.all_roots.insert(root_s.clone());
                    tracker.moved_vars.push(root_s);
                }
                ParamMode::Read => {
                    if tracker.edit_roots.contains(&root_s) {
                        self.push(
                            arg.span,
                            format!(
                                "MVS aliasing violation: `{root}` cannot be passed as `read` while exclusively borrowed via `edit` in the same call"
                            ),
                            None,
                        );
                    } else if tracker.moved_vars.contains(&root_s) {
                        self.push(
                            arg.span,
                            format!(
                                "MVS aliasing violation: `{root}` cannot be passed as `read` while moved via `take` in the same call"
                            ),
                            None,
                        );
                    }
                    tracker.all_roots.insert(root_s);
                }
            }
        } else if param.mode == ParamMode::Edit {
            self.push(
                arg.span,
                format!(
                    "`edit` argument for `{}` must be a mutable variable or field",
                    param.name
                ),
                None,
            );
        }
    }

    fn check_call_against_sig(
        &mut self,
        sig: &FnSig,
        args: &[CallArg],
        span: Span,
    ) -> Option<TypeExpr> {
        self.check_call_effects(sig, span);
        if args.len() != sig.params.len() {
            self.push(
                span,
                format!(
                    "function `{}` expects {} argument(s), got {}",
                    sig.name,
                    sig.params.len(),
                    args.len()
                ),
                None,
            );
            return Some(sig.ret.clone());
        }
        let mut tracker = CallAliasTracker::default();
        for (arg, param) in args.iter().zip(sig.params.iter()) {
            let before_arg_moved = self.moved_ids.clone();
            self.check_call_arg_value(sig, arg, param);
            self.check_call_arg_aliasing(&sig.name, arg, param, &mut tracker);
            for prev_root in &tracker.all_roots {
                if arg.expr.root_var() == Some(prev_root.as_str()) {
                    continue;
                }
                if let Some(b) = self.locals.get(prev_root)
                    && !before_arg_moved.contains(&b.id)
                    && self.moved_ids.contains(&b.id)
                {
                    self.push(
                        arg.span,
                        format!(
                            "MVS aliasing violation: `{prev_root}` cannot be moved via `take` while also accessed in the same call to `{}`",
                            sig.name
                        ),
                        None,
                    );
                }
            }
            if !self.in_contract
                && (param.mode == ParamMode::Take || arg.mode == ParamMode::Take)
                && let Some(root) = arg.expr.root_var()
                && let Some(b) = self.locals.get(root)
            {
                self.moved_ids.insert(b.id);
            }
        }
        Some(sig.ret.clone())
    }

    fn check_record_ctor(
        &mut self,
        kind: &str,
        callee: &str,
        fields: &[Field],
        args: &[CallArg],
        span: Span,
    ) {
        if args.len() != fields.len() {
            self.push(
                span,
                format!(
                    "{kind} `{callee}` expects {} field(s), got {}",
                    fields.len(),
                    args.len()
                ),
                None,
            );
        }
        let mut seen_fields = BTreeSet::new();
        let mut seen_roots = BTreeSet::new();
        for (i, arg) in args.iter().enumerate() {
            let expected_field = match &arg.name {
                Some(n) => fields.iter().find(|f| f.name == *n),
                None => fields.get(i),
            };
            let Some(ef) = expected_field else {
                if let Some(n) = &arg.name {
                    self.push(
                        arg.span,
                        format!("{kind} `{callee}` has no field `{n}`"),
                        None,
                    );
                }
                let _ = self.check_expr(&arg.expr);
                continue;
            };
            if !seen_fields.insert(ef.name.clone()) {
                self.push(
                    arg.span,
                    format!(
                        "duplicate field `{}` in {kind} `{callee}` constructor",
                        ef.name
                    ),
                    None,
                );
            }
            if arg.mode == ParamMode::Edit {
                self.push(
                    arg.span,
                    format!("cannot pass `edit` argument in {kind} `{callee}` constructor"),
                    None,
                );
            }
            if self.in_contract && arg.mode == ParamMode::Take {
                self.push(
                    arg.span,
                    "cannot move (`take`) a value inside a `requires`/`ensures` contract clause",
                    None,
                );
            }
            let before_arg_moved = self.moved_ids.clone();
            let arg_ty = match (&arg.mode, &arg.expr) {
                (ParamMode::Take, Expr::Var(vname, vspan)) => {
                    let ty = self.check_var(vname, *vspan, true, Some(&ef.ty));
                    if !self.in_contract
                        && let Some(b) = self.locals.get(vname)
                    {
                        self.moved_ids.insert(b.id);
                    }
                    ty
                }
                _ => self.check_expr_expected(&arg.expr, Some(&ef.ty)),
            };
            for prev_root in &seen_roots {
                if let Some(b) = self.locals.get(prev_root)
                    && !before_arg_moved.contains(&b.id)
                    && self.moved_ids.contains(&b.id)
                {
                    self.push(
                        arg.span,
                        format!(
                            "MVS aliasing violation: `{prev_root}` cannot be moved via `take` while also accessed in the same {kind} `{callee}` constructor"
                        ),
                        None,
                    );
                }
            }
            if let Some(root) = arg.expr.root_var() {
                seen_roots.insert(root.to_string());
            }
            if let Some(actual) = arg_ty
                && !self.table.types_equal(&actual, &ef.ty)
            {
                self.push(
                    arg.span,
                    format!(
                        "field `{}` of `{callee}` expects `{}`, got `{actual}`",
                        ef.name, ef.ty
                    ),
                    None,
                );
            }
        }
        if args.len() == fields.len() {
            for f in fields {
                if !seen_fields.contains(&f.name) {
                    self.push(
                        span,
                        format!(
                            "missing field `{}` in {kind} `{callee}` constructor",
                            f.name
                        ),
                        None,
                    );
                }
            }
        }
    }

    pub fn check_call(
        &mut self,
        callee: &str,
        args: &[CallArg],
        span: Span,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        if let Some(rec) = self.table.records.get(callee).cloned() {
            self.check_record_ctor("record", callee, &rec.fields, args, span);
            return Some(TypeExpr::named(callee));
        }
        if let Some(choice_name) = self.table.variants_to_choice.get(callee).cloned()
            && let Some(choice) = self.table.choices.get(&choice_name).cloned()
            && let Some(variant) = choice.variants.iter().find(|v| v.name == callee)
        {
            self.check_record_ctor("variant", callee, &variant.fields, args, span);
            return Some(TypeExpr::named(choice_name));
        }
        if let Some(sig) = self.table.functions.get(callee).cloned() {
            return self.check_call_against_sig(&sig, args, span);
        }
        // @sace-calls check_builtin_variant_call
        if let Some(res) =
            check_builtin_variant_call(self, callee, args, span, expected)
        {
            return res;
        }
        if matches!(callee, "arrayLength" | "arrayGet") {
            let expected_arity = if callee == "arrayLength" { 1 } else { 2 };
            if args.len() != expected_arity {
                self.push(
                    span,
                    format!(
                        "`{callee}` expects {expected_arity} argument(s), got {}",
                        args.len()
                    ),
                    None,
                );
                return None;
            }
            let arr_ty = self.check_expr(&args[0].expr)?;
            let TypeExpr::Array { elem, .. } = arr_ty else {
                self.push(
                    args[0].span,
                    format!("`{callee}` expects fixed `Array<Item, size>`, got `{arr_ty}`"),
                    None,
                );
                return None;
            };
            if callee == "arrayLength" {
                return Some(TypeExpr::named("Int"));
            }
            if let Some(idx_ty) =
                self.check_expr_expected(&args[1].expr, Some(&TypeExpr::named("Int")))
                && !self.table.types_equal(&idx_ty, &TypeExpr::named("Int"))
            {
                self.push(
                    args[1].span,
                    format!("`arrayGet` index expects `Int`, got `{idx_ty}`"),
                    None,
                );
            }
            return Some(*elem);
        }
        if let Some(sig) = super::builtins::builtin_fn_sig(callee) {
            return self.check_call_against_sig(&sig, args, span);
        }
        self.push(span, format!("unknown function or type `{callee}`"), None);
        None
    }

    pub fn check_method_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[CallArg],
        span: Span,
    ) -> Option<TypeExpr> {
        let recv_ty = self.check_expr(receiver)?;
        if let TypeExpr::Named(iface_name) = &recv_ty
            && let Some(iface) = self.table.interfaces.get(iface_name)
        {
            if let Some(sig) = iface.methods.iter().find(|m| m.name == method).cloned() {
                return self.check_call_against_sig(&sig, args, span);
            }
            self.push(span, format!("interface `{iface_name}` has no method `{method}`"), None);
            return None;
        }
        self.push(span, format!("cannot call method `{method}` on type `{recv_ty}`"), None);
        None
    }
}
