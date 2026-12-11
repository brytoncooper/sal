//! Statement-level lowering of expression-valued `if`/`match` and `for` ranges.
//!
//! Every branch expression becomes a fresh `var sal_brN: T = <zero>` followed by a
//! `Stmt::If` / `Stmt::Match` whose value tails assign `sal_brN`. Earlier sibling operands
//! that could observe the branch's effects are hoisted into ordered temporaries first, and
//! a short-circuit `&&` / `||` whose right side holds a branch stays lazy through a guarded
//! `sal_scN` flag. A `for var in start..end` loop becomes
//!
//! ```text
//! var sal_ixN: T = start
//! let sal_hiN: T = end
//! while sal_ixN < sal_hiN
//!   let var: T = sal_ixN
//!   sal_ixN = sal_ixN + 1   // before the body: `continue` never skips it, never overflows
//!   body
//! end
//! ```
//!
//! so both bounds are evaluated once and `MAX - 1 .. MAX` never steps past `MAX`.

#![forbid(unsafe_code)]

use super::common::{EmitContext, resolve_ctor_field};
use super::p111_walk::{Node, assigned_roots, bound_names, branch_diverges, contains_branch, is_loose, walk_stmts};
use sal_core::ast::{
    BinOp, CallArg, Expr, FnDecl, MatchArm, ParamMode, Pattern, Span, Stmt, TypeExpr, UnaryOp,
};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

/// Where a branch's value goes: a temporary of a known type, or nowhere (statement position).
pub(super) type Sink<'s> = Option<(&'s str, &'s TypeExpr)>;

/// A branch body plus the pattern bindings in scope inside it.
type ScopedBody<'b> = (&'b [Stmt], Vec<(String, TypeExpr)>);

pub(super) fn bool_ty() -> TypeExpr {
    TypeExpr::named("Bool")
}

pub(super) fn let_stmt(mutable: bool, name: &str, ty: &TypeExpr, value: Expr, span: Span) -> Stmt {
    Stmt::Let { mutable, name: name.to_string(), ty: Some(ty.clone()), value, span }
}

pub(super) fn assign(name: &str, value: Expr, span: Span) -> Stmt {
    Stmt::Assign { target: Expr::Var(name.to_string(), span), value, span }
}

/// Literals and places nothing inside a later branch writes keep their position.
fn must_hoist(expr: &Expr, assigned: &BTreeSet<String>) -> bool {
    if matches!(expr, Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..))
        || expr.is_untyped_numeric()
    {
        return false;
    }
    match (expr.place_path(), expr.root_var()) {
        (Some(_), Some(root)) => assigned.contains(root),
        _ => true,
    }
}

pub(super) struct Lowerer<'a> {
    pub(super) ctx: &'a EmitContext,
    pub(super) ret: TypeExpr,
    pub(super) locals: BTreeMap<String, TypeExpr>,
    pub(super) occupied: BTreeSet<String>,
    pub(super) bindings: BTreeMap<String, usize>,
    /// Set once a lowered statement always diverges; the rest of its block is dead.
    pub(super) diverged: bool,
}

impl Lowerer<'_> {
    pub(super) fn fresh(&mut self, stem: &str) -> String {
        let mut n = 0usize;
        loop {
            let name = format!("{stem}{n}");
            n += 1;
            if self.occupied.insert(name.clone()) {
                return name;
            }
        }
    }

    // @sace-calls branch_type
    pub(super) fn ty_of(&mut self, expr: &Expr) -> Option<TypeExpr> {
        match expr {
            Expr::If { .. } | Expr::Match { .. } => self.branch_type(expr),
            _ => self.ctx.infer_expr_type(expr, &self.locals),
        }
    }

    pub(super) fn arm_bindings(&self, scr_ty: Option<&TypeExpr>, arm: &MatchArm) -> Vec<(String, TypeExpr)> {
        let (Pattern::Variant { name, bindings }, Some(scr_ty)) = (&arm.pattern, scr_ty) else {
            return Vec::new();
        };
        let Ok((_, variant)) = self.ctx.resolve_variant_pattern(scr_ty, name, "p111") else {
            return Vec::new();
        };
        bindings
            .iter()
            .zip(&variant.fields)
            .filter(|(binding, _)| binding.as_str() != "_")
            .map(|(binding, field)| (binding.clone(), field.ty.clone()))
            .collect()
    }

    /// Type of the value tails of a branch expression (untyped literals only as a fallback).
    // @sace-calls ty_of
    // @sace-calls arm_bindings
    fn branch_type(&mut self, expr: &Expr) -> Option<TypeExpr> {
        let bodies: Vec<ScopedBody<'_>> = match expr {
            Expr::If { then_body, else_body, .. } => {
                vec![(then_body.as_slice(), Vec::new()), (else_body.as_slice(), Vec::new())]
            }
            Expr::Match { scrutinee, arms, .. } => {
                let scr_ty = self.ty_of(scrutinee);
                arms.iter().map(|arm| (arm.body.as_slice(), self.arm_bindings(scr_ty.as_ref(), arm))).collect()
            }
            _ => return self.ty_of(expr),
        };
        let mut fallback = None;
        for (body, binds) in bodies {
            let Some((Stmt::Expr { expr: tail, .. }, init)) = body.split_last() else { continue };
            let saved = self.locals.clone();
            self.locals.extend(binds);
            for stmt in init {
                if let Stmt::Let { name, ty, value, .. } = stmt
                    && let Some(t) = ty.clone().or_else(|| self.ty_of(value))
                {
                    self.locals.insert(name.clone(), t);
                }
            }
            let found = self.ty_of(tail);
            self.locals = saved;
            match found {
                Some(t) if !tail.is_untyped_numeric() => return Some(t),
                found => fallback = fallback.or(found),
            }
        }
        fallback
    }

    /// A value of `ty` used only to initialise a branch temporary before every path assigns it.
    fn zero(&self, ty: &TypeExpr, depth: usize) -> Option<Expr> {
        let span = Span::default();
        if depth > 8 {
            return None;
        }
        let fields_of = |fields: &[sal_core::ast::Field]| -> Option<Vec<CallArg>> {
            fields
                .iter()
                .map(|f| {
                    let expr = self.zero(&f.ty, depth + 1)?;
                    Some(CallArg { mode: ParamMode::Read, name: Some(f.name.clone()), expr, span })
                })
                .collect()
        };
        match self.ctx.resolve_base(ty) {
            TypeExpr::Named(n) => match n.as_str() {
                "Bool" => Some(Expr::BoolLit(false, span)),
                "Unit" => Some(Expr::Var("Unit".to_string(), span)),
                "Bytes" => Some(Expr::Call { callee: "bytesNew".to_string(), args: Vec::new(), span, type_args: Vec::new() }),
                "String" => Some(Expr::StrLit(String::new(), span)),
                "Float" | "Float64" | "Float32" => Some(Expr::FloatLit(0.0, "0.0".to_string(), span)),
                "Decimal" => Some(Expr::IntLit(0, span)),
                other if IntWidth::from_type_name(other).is_some() => Some(Expr::IntLit(0, span)),
                other => {
                    if let Some(record) = self.ctx.records.get(other) {
                        let args = fields_of(&record.fields)?;
                        return Some(Expr::Call { callee: other.to_string(), args, span, type_args: Vec::new() });
                    }
                    let variant = self.ctx.choices.get(other)?.variants.first()?;
                    if variant.fields.is_empty() {
                        return Some(Expr::Var(variant.name.clone(), span));
                    }
                    Some(Expr::Call { callee: variant.name.clone(), args: fields_of(&variant.fields)?, span, type_args: Vec::new() })
                }
            },
            TypeExpr::Array { elem, size } => {
                Some(Expr::ArrayLit { elements: vec![self.zero(elem, depth + 1)?; *size], span })
            }
            TypeExpr::Generic { .. } => None,
        }
    }

    // @sace-calls ty_of
    fn operand_types(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> (Option<TypeExpr>, Option<TypeExpr>) {
        if matches!(op, BinOp::And | BinOp::Or) {
            return (Some(bool_ty()), Some(bool_ty()));
        }
        let arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) || op.is_bitwise();
        let shared = if !is_loose(lhs) {
            self.ty_of(lhs)
        } else if !is_loose(rhs) && !matches!(op, BinOp::Shl | BinOp::Shr) {
            self.ty_of(rhs)
        } else if arith {
            expected.cloned()
        } else {
            None
        };
        if matches!(op, BinOp::Shl | BinOp::Shr) && !is_loose(rhs) {
            let count = self.ty_of(rhs);
            return (shared, count);
        }
        (shared.clone(), shared)
    }

    // @sace-calls contains_branch
    // @sace-calls ty_of
    // @sace-calls is_loose
    fn arg_types(&mut self, callee: &str, args: &[CallArg], expected: Option<&TypeExpr>) -> Vec<Option<TypeExpr>> {
        if let Some(sig) = self.ctx.functions.get(callee) {
            return (0..args.len()).map(|i| sig.params.get(i).map(|p| p.ty.clone())).collect();
        }
        let variant_fields = self
            .ctx
            .variants
            .get(callee)
            .and_then(|choice| self.ctx.choices.get(choice))
            .and_then(|choice| choice.variants.iter().find(|v| v.name == callee))
            .map(|v| &v.fields);
        if let Some(fields) = self.ctx.records.get(callee).map(|r| &r.fields).or(variant_fields) {
            return args
                .iter()
                .enumerate()
                .map(|(i, arg)| resolve_ctor_field(arg, i, fields).map(|f| f.ty.clone()))
                .collect();
        }
        if matches!(callee, "rotateLeft" | "rotateRight")
            && let [value, _] = args
            && is_loose(&value.expr)
        {
            let int = expected.filter(|t| self.ctx.int_width(t).is_some()).cloned();
            return vec![int, None];
        }
        if callee == "assertEq"
            && let [lhs, rhs] = args
        {
            let typed = if is_loose(&lhs.expr) { &rhs.expr } else { &lhs.expr };
            let ty = if contains_branch(typed) { None } else { self.ty_of(typed) };
            return vec![ty.clone(), ty];
        }
        vec![None; args.len()]
    }

    /// Lowers sibling operands left to right, hoisting earlier ones a later branch could disturb.
    // @sace-calls contains_branch
    // @sace-calls assigned_roots
    // @sace-calls must_hoist
    // @sace-calls fresh
    // @sace-calls let_stmt
    // @sace-calls expr
    fn children(&mut self, kids: &[(&Expr, Option<TypeExpr>, bool)], out: &mut Vec<Stmt>) -> Vec<Expr> {
        let mut done: Vec<Expr> = Vec::with_capacity(kids.len());
        for (child, ty, _) in kids {
            if self.diverged {
                // An earlier operand always diverges: later operands are dead code.
                done.push((*child).clone());
                continue;
            }
            if contains_branch(child) {
                let assigned = assigned_roots(child);
                for (slot, (_, slot_ty, is_edit)) in done.iter_mut().zip(kids) {
                    if *is_edit || !must_hoist(slot, &assigned) {
                        continue;
                    }
                    let Some(t) = slot_ty.clone().or_else(|| self.ctx.infer_expr_type(slot, &self.locals)) else {
                        continue;
                    };
                    let tmp = self.fresh("sal_ev");
                    let span = slot.span();
                    let value = std::mem::replace(slot, Expr::Var(tmp.clone(), span));
                    out.push(let_stmt(false, &tmp, &t, value, span));
                    self.locals.insert(tmp, t);
                }
            }
            done.push(self.expr(child, ty.as_ref(), out));
        }
        done
    }

    // @sace-calls expr
    // @sace-calls fresh
    // @sace-calls let_stmt
    // @sace-calls assign
    // @sace-calls bool_ty
    fn short_circuit(&mut self, is_and: bool, lhs: &Expr, rhs: &Expr, span: Span, out: &mut Vec<Stmt>) -> Expr {
        let b = bool_ty();
        let left = self.expr(lhs, Some(&b), out);
        let flag = self.fresh("sal_sc");
        out.push(let_stmt(true, &flag, &b, left, span));
        self.locals.insert(flag.clone(), b.clone());
        let mut lazy = Vec::new();
        let right = self.expr(rhs, Some(&b), &mut lazy);
        if self.diverged {
            // The right side always diverges when evaluated; the flag keeps the left value.
            self.diverged = false;
        } else {
            lazy.push(assign(&flag, right, span));
        }
        let var = Expr::Var(flag, span);
        let guard = if is_and { var.clone() } else { Expr::Unary { op: UnaryOp::Not, expr: Box::new(var.clone()), span } };
        out.push(Stmt::If { cond: guard, then_body: lazy, else_body: Vec::new(), span });
        var
    }

    // @sace-calls contains_branch
    // @sace-calls branch_type
    // @sace-calls zero
    // @sace-calls fresh
    // @sace-calls let_stmt
    // @sace-calls branch_stmt
    // @sace-calls short_circuit
    // @sace-calls operand_types
    // @sace-calls children
    // @sace-calls arg_types
    // @sace-calls bool_ty
    // @sace-calls branch_diverges
    pub(super) fn expr(&mut self, expr: &Expr, expected: Option<&TypeExpr>, out: &mut Vec<Stmt>) -> Expr {
        if !contains_branch(expr) {
            return expr.clone();
        }
        match expr {
            Expr::If { .. } | Expr::Match { .. } if branch_diverges(expr) => {
                // No branch yields a value (`Never`): emit it as a statement, drop the rest.
                self.branch_stmt(expr, None, out);
                self.diverged = true;
                expr.clone()
            }
            Expr::If { span, .. } | Expr::Match { span, .. } => {
                let Some(ty) = expected.cloned().or_else(|| self.branch_type(expr)) else { return expr.clone() };
                let Some(zero) = self.zero(&ty, 0) else { return expr.clone() };
                let tmp = self.fresh("sal_br");
                out.push(let_stmt(true, &tmp, &ty, zero, *span));
                self.locals.insert(tmp.clone(), ty.clone());
                self.branch_stmt(expr, Some((&tmp, &ty)), out);
                Expr::Var(tmp, *span)
            }
            Expr::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, span } if contains_branch(rhs) => {
                self.short_circuit(*op == BinOp::And, lhs, rhs, *span, out)
            }
            Expr::Binary { op, lhs, rhs, span } => {
                let (lt, rt) = self.operand_types(*op, lhs, rhs, expected);
                match <[Expr; 2]>::try_from(self.children(&[(lhs.as_ref(), lt, false), (rhs.as_ref(), rt, false)], out)) {
                    Ok([l, r]) => Expr::Binary { op: *op, lhs: Box::new(l), rhs: Box::new(r), span: *span },
                    Err(_) => expr.clone(),
                }
            }
            Expr::Unary { op, expr: inner, span } => {
                let want = if *op == UnaryOp::Not { Some(bool_ty()) } else { expected.cloned() };
                Expr::Unary { op: *op, expr: Box::new(self.expr(inner, want.as_ref(), out)), span: *span }
            }
            Expr::Cast { expr: inner, ty, span } => {
                Expr::Cast { expr: Box::new(self.expr(inner, None, out)), ty: ty.clone(), span: *span }
            }
            Expr::UnitWrap { expr: inner, unit, span } => {
                let base = self.ctx.units.get(unit).cloned();
                Expr::UnitWrap { expr: Box::new(self.expr(inner, base.as_ref(), out)), unit: unit.clone(), span: *span }
            }
            Expr::FieldAccess { base, field, span } => {
                Expr::FieldAccess { base: Box::new(self.expr(base, None, out)), field: field.clone(), span: *span }
            }
            Expr::Call { callee, args, span, type_args } => {
                let tys = self.arg_types(callee, args, expected);
                let kids: Vec<_> = args.iter().zip(tys).map(|(a, t)| (&a.expr, t, a.mode == ParamMode::Edit)).collect();
                let values = self.children(&kids, out);
                let args = args.iter().zip(values).map(|(a, expr)| CallArg { expr, ..a.clone() }).collect();
                Expr::Call { callee: callee.clone(), args, span: *span, type_args: type_args.clone() }
            }
            Expr::ArrayLit { elements, span } => {
                let elem = match expected.map(|t| self.ctx.resolve_base(t)) {
                    Some(TypeExpr::Array { elem, .. }) => Some((**elem).clone()),
                    _ => elements
                        .iter()
                        .find(|e| !e.is_untyped_numeric() && !contains_branch(e))
                        .and_then(|e| self.ctx.infer_expr_type(e, &self.locals)),
                };
                let kids: Vec<_> = elements.iter().map(|e| (e, elem.clone(), false)).collect();
                Expr::ArrayLit { elements: self.children(&kids, out), span: *span }
            }
            Expr::MethodCall { receiver, method, args, span } => {
                let mut kids = vec![(receiver.as_ref(), None, false)];
                kids.extend(args.iter().map(|a| (&a.expr, None, a.mode == ParamMode::Edit)));
                let mut values = self.children(&kids, out).into_iter();
                let receiver = Box::new(values.next().unwrap_or_else(|| (**receiver).clone()));
                let args = args.iter().zip(values).map(|(a, expr)| CallArg { expr, ..a.clone() }).collect();
                Expr::MethodCall { receiver, method: method.clone(), args, span: *span }
            }
            Expr::Try { expr: inner, span } => Expr::Try { expr: Box::new(self.expr(inner, None, out)), span: *span },
            Expr::Old { expr: inner, span } => Expr::Old { expr: Box::new(self.expr(inner, expected, out)), span: *span },
            _ => expr.clone(),
        }
    }

}

/// Lowers branch expressions and `for` ranges in one function body (contracts are untouched).
// @sace-calls block
// @sace-calls walk_stmts
// @sace-calls bound_names
pub(crate) fn lower_fn(f: &FnDecl, ctx: &EmitContext) -> FnDecl {
    let mut lowerer = Lowerer {
        ctx,
        ret: f.sig.ret.clone(),
        locals: BTreeMap::new(),
        occupied: BTreeSet::new(),
        bindings: BTreeMap::new(),
        diverged: false,
    };
    let globals = ctx.functions.keys().chain(ctx.records.keys()).chain(ctx.choices.keys());
    lowerer.occupied.extend(globals.chain(ctx.variants.keys()).chain(ctx.units.keys()).cloned());
    for param in &f.sig.params {
        lowerer.locals.insert(param.name.clone(), param.ty.clone());
        lowerer.occupied.insert(param.name.clone());
        *lowerer.bindings.entry(param.name.clone()).or_default() += 1;
    }
    let (mut occupied, mut bindings) = (BTreeSet::new(), BTreeMap::<String, usize>::new());
    walk_stmts(&f.body, &mut |node| {
        if let Node::Expr(Expr::Var(name, _)) = node {
            occupied.insert(name.clone());
        }
        for name in bound_names(node) {
            occupied.insert(name.to_string());
            *bindings.entry(name.to_string()).or_default() += 1;
        }
    });
    lowerer.occupied.extend(occupied);
    for (name, count) in bindings {
        *lowerer.bindings.entry(name).or_default() += count;
    }
    let body = lowerer.block(&f.body);
    FnDecl { sig: f.sig.clone(), contracts: f.contracts.clone(), body }
}
