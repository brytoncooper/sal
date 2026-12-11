use super::builtins::{check_array_builtin_call, check_builtin_variant_call};
use super::exprs::{collect_expr_root_vars, expr_contains_try};
use super::{FnChecker, table};
use crate::ast::{CallArg, Expr, Field, FnSig, Param, ParamMode, Span, TypeExpr};
use std::collections::BTreeSet;

#[derive(Default)]
struct CallAliasTracker {
    edit_roots: BTreeSet<String>,
    taken_roots: BTreeSet<String>,
    all_roots: BTreeSet<String>,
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

    fn check_try_with_must_args(&mut self, args: &[CallArg], arg_is_must: &[bool], span: Span) {
        // @sace-calls expr_contains_try
        let has_try: Vec<bool> = args.iter().map(|a| expr_contains_try(&a.expr)).collect();
        let conflict = has_try.iter().enumerate().any(|(i, &is_try)| {
            is_try
                && arg_is_must
                    .iter()
                    .enumerate()
                    .any(|(j, &is_must)| i != j && is_must)
        });
        if conflict {
            self.push(
                span,
                "cannot combine `try` with linear `must` argument in the same call or constructor; bind the `try` result first",
                Some("bind `let v = try ...` before moving or constructing linear `must` values".to_string()),
            );
        }
    }

    fn check_call_arg_value(
        &mut self,
        sig: &FnSig,
        arg: &CallArg,
        param: &Param,
    ) -> Option<TypeExpr> {
        if arg.mode != param.mode {
            self.push(
                arg.span,
                format!("argument for `{}` expects mode `{}`, got `{}`", param.name, param.mode, arg.mode),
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
        // @sace-calls check_expr_for_sink
        let arg_ty = match (&arg.mode, &arg.expr) {
            (ParamMode::Take, Expr::Var(vname, vspan)) => {
                self.check_var(vname, *vspan, true, Some(&param.ty))
            }
            _ if param.mode == ParamMode::Take => {
                self.check_expr_for_sink(&arg.expr, Some(&param.ty))
            }
            _ => self.check_expr_expected(&arg.expr, Some(&param.ty)),
        };
        if let Some(actual) = &arg_ty {
            if !self.table.types_equal(actual, &param.ty) {
                self.push(
                    arg.span,
                    format!("argument `{}` to `{}` expects `{}`, got `{actual}`", param.name, sig.name, param.ty),
                    None,
                );
            }
            if table::contains_secret(self.table, actual)
                && sig.effects.contains_any(&["log", "net", "io", "ffi", "hw"])
            {
                self.push(
                    arg.span,
                    format!("information-flow violation: cannot pass `{actual}` into `{}` with effects {}", sig.name, sig.effects),
                    Some("redact or authorize the secret before passing to an I/O sink".to_string()),
                );
            }
        }
        arg_ty
    }

    fn check_read_roots_aliasing(
        &mut self,
        roots: &BTreeSet<String>,
        span: Span,
        tracker: &mut CallAliasTracker,
    ) {
        for root_s in roots {
            if tracker.edit_roots.contains(root_s) {
                self.push(
                    span,
                    format!("MVS aliasing violation: `{root_s}` cannot be passed as `read` while exclusively borrowed via `edit` in the same call"),
                    None,
                );
            } else if tracker.taken_roots.contains(root_s) {
                self.push(
                    span,
                    format!("MVS aliasing violation: `{root_s}` cannot be passed as `read` while moved via `take` in the same call"),
                    None,
                );
            }
            tracker.all_roots.insert(root_s.clone());
        }
    }

    fn check_call_arg_aliasing(
        &mut self,
        sig_name: &str,
        arg: &CallArg,
        param: &Param,
        arg_roots: &BTreeSet<String>,
        tracker: &mut CallAliasTracker,
    ) {
        // @sace-calls check_read_roots_aliasing
        match param.mode {
            ParamMode::Edit => {
                if let Some(root) = arg.expr.root_var() {
                    let root_s = root.to_string();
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
                            format!("MVS aliasing violation: `{root}` cannot be passed as `edit` while also accessed in the same call to `{sig_name}`"),
                            None,
                        );
                    }
                    tracker.all_roots.insert(root_s);
                } else {
                    self.push(
                        arg.span,
                        format!("`edit` argument for `{}` must be a mutable variable or field", param.name),
                        None,
                    );
                    tracker.all_roots.extend(arg_roots.iter().cloned());
                }
            }
            ParamMode::Take => {
                if let Some(root) = arg.expr.root_var() {
                    let root_s = root.to_string();
                    if tracker.edit_roots.contains(&root_s) || tracker.all_roots.contains(&root_s) {
                        self.push(
                            arg.span,
                            format!("MVS aliasing violation: `{root}` cannot be moved via `take` while also accessed in the same call"),
                            None,
                        );
                    }
                    tracker.all_roots.insert(root_s.clone());
                    tracker.taken_roots.insert(root_s);
                } else {
                    self.check_read_roots_aliasing(arg_roots, arg.span, tracker);
                }
            }
            ParamMode::Read => self.check_read_roots_aliasing(arg_roots, arg.span, tracker),
        }
    }

    fn check_call_against_sig(
        &mut self,
        sig: &FnSig,
        args: &[CallArg],
        span: Span,
    ) -> Option<TypeExpr> {
        // @sace-calls check_try_with_must_args, collect_expr_root_vars
        self.check_call_effects(sig, span);
        if args.len() != sig.params.len() {
            self.push(
                span,
                format!("function `{}` expects {} argument(s), got {}", sig.name, sig.params.len(), args.len()),
                None,
            );
            return Some(sig.ret.clone());
        }
        let mut tracker = CallAliasTracker::default();
        let mut arg_is_must = Vec::with_capacity(args.len());
        for (arg, param) in args.iter().zip(sig.params.iter()) {
            let before_arg_moved = self.moved_ids.clone();
            let arg_ty = self.check_call_arg_value(sig, arg, param);
            arg_is_must.push(
                arg_ty.as_ref().is_some_and(|t| self.table.is_must_type(t))
                    || self.table.is_must_type(&param.ty),
            );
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
                        format!("MVS aliasing violation: `{prev_root}` cannot be moved via `take` while also accessed in the same call to `{}`", sig.name),
                        None,
                    );
                }
            }
            let mut arg_roots = BTreeSet::new();
            collect_expr_root_vars(&arg.expr, &mut arg_roots);
            self.check_call_arg_aliasing(&sig.name, arg, param, &arg_roots, &mut tracker);
            for root_s in &arg_roots {
                if let Some(b) = self.locals.get(root_s)
                    && !before_arg_moved.contains(&b.id)
                    && self.moved_ids.contains(&b.id)
                {
                    tracker.taken_roots.insert(root_s.clone());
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
        self.check_try_with_must_args(args, &arg_is_must, span);
        Some(sig.ret.clone())
    }

    fn check_ctor_arg(
        &mut self,
        kind: &str,
        callee: &str,
        ef: &Field,
        arg: &CallArg,
        seen_roots: &mut BTreeSet<String>,
        taken_roots: &mut BTreeSet<String>,
    ) -> bool {
        // @sace-calls collect_expr_root_vars
        if arg.mode == ParamMode::Edit {
            self.push(arg.span, format!("cannot pass `edit` argument in {kind} `{callee}` constructor"), None);
        }
        if self.in_contract && arg.mode == ParamMode::Take {
            self.push(arg.span, "cannot move (`take`) a value inside a `requires`/`ensures` contract clause", None);
        }
        let before_arg_moved = self.moved_ids.clone();
        let arg_ty = match (&arg.mode, &arg.expr) {
            (ParamMode::Take, Expr::Var(vname, vspan)) => {
                let ty = self.check_var(vname, *vspan, true, Some(&ef.ty));
                if !self.in_contract && let Some(b) = self.locals.get(vname) {
                    self.moved_ids.insert(b.id);
                }
                ty
            }
            // @sace-calls check_expr_for_sink
            (ParamMode::Take, _) => {
                self.push(
                    arg.span,
                    "cannot `take` from non-variable expression; bind or `take` the whole variable",
                    None,
                );
                self.check_expr_for_sink(&arg.expr, Some(&ef.ty))
            }
            _ => self.check_expr_for_sink(&arg.expr, Some(&ef.ty)),
        };
        let mut arg_roots = BTreeSet::new();
        collect_expr_root_vars(&arg.expr, &mut arg_roots);
        for root in &arg_roots {
            if taken_roots.contains(root) {
                self.push(
                    arg.span,
                    format!("MVS aliasing violation: `{root}` cannot be accessed while moved via `take` in the same {kind} `{callee}` constructor"),
                    None,
                );
            }
        }
        for prev_root in seen_roots.iter() {
            if let Some(b) = self.locals.get(prev_root)
                && !before_arg_moved.contains(&b.id)
                && self.moved_ids.contains(&b.id)
            {
                self.push(
                    arg.span,
                    format!("MVS aliasing violation: `{prev_root}` cannot be moved via `take` while also accessed in the same {kind} `{callee}` constructor"),
                    None,
                );
            }
        }
        if let (ParamMode::Take, Expr::Var(vname, _)) = (&arg.mode, &arg.expr) {
            taken_roots.insert(vname.clone());
        }
        for root in &arg_roots {
            if let Some(b) = self.locals.get(root)
                && !before_arg_moved.contains(&b.id)
                && self.moved_ids.contains(&b.id)
            {
                taken_roots.insert(root.clone());
            }
        }
        seen_roots.extend(arg_roots);
        if let Some(actual) = &arg_ty
            && !self.table.types_equal(actual, &ef.ty)
        {
            self.push(arg.span, format!("field `{}` of `{callee}` expects `{}`, got `{actual}`", ef.name, ef.ty), None);
        }
        arg_ty.as_ref().is_some_and(|t| self.table.is_must_type(t))
            || self.table.is_must_type(&ef.ty)
    }

    fn check_record_ctor(
        &mut self,
        kind: &str,
        callee: &str,
        fields: &[Field],
        args: &[CallArg],
        span: Span,
    ) {
        // @sace-calls check_ctor_arg, check_try_with_must_args, collect_expr_root_vars
        if args.len() != fields.len() {
            self.push(span, format!("{kind} `{callee}` expects {} field(s), got {}", fields.len(), args.len()), None);
        }
        let mut seen_fields = BTreeSet::new();
        let mut seen_roots = BTreeSet::new();
        let mut taken_roots = BTreeSet::new();
        let mut arg_is_must = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let expected_field = match &arg.name {
                Some(n) => fields.iter().find(|f| f.name == *n),
                None => fields.get(i),
            };
            let Some(ef) = expected_field else {
                if let Some(n) = &arg.name {
                    self.push(arg.span, format!("{kind} `{callee}` has no field `{n}`"), None);
                }
                let ty = self.check_expr(&arg.expr);
                collect_expr_root_vars(&arg.expr, &mut seen_roots);
                arg_is_must.push(ty.as_ref().is_some_and(|t| self.table.is_must_type(t)));
                continue;
            };
            if !seen_fields.insert(ef.name.clone()) {
                self.push(arg.span, format!("duplicate field `{}` in {kind} `{callee}` constructor", ef.name), None);
            }
            let is_must = self.check_ctor_arg(kind, callee, ef, arg, &mut seen_roots, &mut taken_roots);
            arg_is_must.push(is_must);
        }
        self.check_try_with_must_args(args, &arg_is_must, span);
        if args.len() == fields.len() {
            for f in fields {
                if !seen_fields.contains(&f.name) {
                    self.push(span, format!("missing field `{}` in {kind} `{callee}` constructor", f.name), None);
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
        // @sace-calls check_array_builtin_call
        if let Some(res) = check_builtin_variant_call(self, callee, args, span, expected) {
            return res;
        }
        if let Some(res) = check_array_builtin_call(self, callee, args, span) {
            return res;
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
