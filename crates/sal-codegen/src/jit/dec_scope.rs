//! Module-level `Decimal128` usage scan shared with `SAL-MIR` lowering: a module that never
//! mentions `Decimal` (in a type, a `decimal*` builtin, or a `sal_rt_dec_*` extern) needs no
//! frame-scoped `Decimal128` handle marks or releases at all.

use sal_core::ast::{Expr, Item, Module, Stmt, TypeExpr};

/// `true` if the type expression names `Decimal` anywhere.
fn type_expr_mentions_decimal(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(name) => name == "Decimal",
        TypeExpr::Generic { args, .. } => args.iter().any(type_expr_mentions_decimal),
        TypeExpr::Array { elem, .. } => type_expr_mentions_decimal(elem),
    }
}

fn expr_mentions_decimal(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(_, _)
        | Expr::FloatLit(_, _, _)
        | Expr::BoolLit(_, _)
        | Expr::StrLit(_, _)
        | Expr::Var(_, _) => false,
        Expr::UnitWrap { expr, .. }
        | Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. } => expr_mentions_decimal(expr),
        Expr::Cast { expr, ty, .. } => {
            type_expr_mentions_decimal(ty) || expr_mentions_decimal(expr)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_mentions_decimal(lhs) || expr_mentions_decimal(rhs)
        }
        Expr::Call { callee, args, .. } => {
            callee.starts_with("decimal")
                || callee.starts_with("sal_rt_dec_")
                || args.iter().any(|a| expr_mentions_decimal(&a.expr))
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_mentions_decimal(receiver)
                || args.iter().any(|a| expr_mentions_decimal(&a.expr))
        }
        // @sace-calls stmts_mention_decimal
        Expr::If { cond, then_body, else_body, .. } => {
            expr_mentions_decimal(cond)
                || stmts_mention_decimal(then_body)
                || stmts_mention_decimal(else_body)
        }
        Expr::Match { scrutinee, arms, .. } => {
            expr_mentions_decimal(scrutinee) || arms.iter().any(|arm| stmts_mention_decimal(&arm.body))
        }
        Expr::ArrayLit { elements, .. } => elements.iter().any(expr_mentions_decimal),
    }
}

fn stmts_mention_decimal(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Let { ty, value, .. } => {
            ty.as_ref().is_some_and(type_expr_mentions_decimal) || expr_mentions_decimal(value)
        }
        Stmt::Assign { target, value, .. } => {
            expr_mentions_decimal(target) || expr_mentions_decimal(value)
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_mentions_decimal(cond)
                || stmts_mention_decimal(then_body)
                || stmts_mention_decimal(else_body)
        }
        Stmt::While { cond, body, .. } => {
            expr_mentions_decimal(cond) || stmts_mention_decimal(body)
        }
        Stmt::ForRange { start, end, body, .. } => {
            expr_mentions_decimal(start) || expr_mentions_decimal(end) || stmts_mention_decimal(body)
        }
        Stmt::Break(_) | Stmt::Continue(_) => false,
        Stmt::Match { scrutinee, arms, .. } => {
            expr_mentions_decimal(scrutinee)
                || arms.iter().any(|arm| stmts_mention_decimal(&arm.body))
        }
        Stmt::Return { value, .. } => value.as_ref().is_some_and(expr_mentions_decimal),
        Stmt::Expr { expr, .. } => expr_mentions_decimal(expr),
    })
}

/// `true` if any item of `sal_mod` mentions `Decimal128` values.
#[must_use]
pub fn module_uses_decimal(sal_mod: &Module) -> bool {
    sal_mod.items.iter().any(|item| match item {
        Item::Unit(u) => type_expr_mentions_decimal(&u.base),
        Item::Record(r) => r.fields.iter().any(|f| type_expr_mentions_decimal(&f.ty)),
        Item::Choice(c) => c
            .variants
            .iter()
            .any(|v| v.fields.iter().any(|f| type_expr_mentions_decimal(&f.ty))),
        Item::Fn(f) => {
            f.sig.params.iter().any(|p| type_expr_mentions_decimal(&p.ty))
                || type_expr_mentions_decimal(&f.sig.ret)
                || stmts_mention_decimal(&f.body)
                || f.contracts.iter().any(|c| match c {
                    sal_core::ast::ContractClause::Requires(e, _)
                    | sal_core::ast::ContractClause::Ensures(e, _) => expr_mentions_decimal(e),
                })
        }
        Item::ExternFn(sig) => {
            sig.name.starts_with("sal_rt_dec_")
                || sig.params.iter().any(|p| type_expr_mentions_decimal(&p.ty))
                || type_expr_mentions_decimal(&sig.ret)
        }
        Item::Interface(_) | Item::Test(_) => false,
    })
}

#[cfg(test)]
mod tests {
    use super::module_uses_decimal;
    use sal_core::parse_module;

    // @sace-calls module_uses_decimal
    #[test]
    fn decimal_mentions_are_detected_in_types_bodies_and_builtins() -> Result<(), String> {
        let plain = "function f(x: Int) returns Int\n  effects none\ndo\n  return x + 1\nend\n";
        let typed = "function f(x: Int) returns Int\n  effects none\ndo\n  let d: Decimal = 1.5\n  return x\nend\n";
        let builtin = "function f(x: Int) returns Int\n  effects none\ndo\n  return decimalMantissa(decimalFromInt(x))\nend\n";
        let field = "record Price\n  amount: Decimal\nend\nfunction f(x: Int) returns Int\n  effects none\ndo\n  return x\nend\n";
        for (src, want) in [(plain, false), (typed, true), (builtin, true), (field, true)] {
            let module = parse_module(src).map_err(|e| e.to_string())?;
            assert_eq!(module_uses_decimal(&module), want, "{src}");
        }
        Ok(())
    }
}
