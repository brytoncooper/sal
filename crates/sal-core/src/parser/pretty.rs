use super::exprs::{POSTFIX_PRECEDENCE, UNARY_PRECEDENCE, binary_precedence};
use crate::ast::{
    BinOp, CallArg, ContractClause, Expr, FnSig, Item, MatchArm, Module, ParamMode, Pattern, Stmt,
    TypeExpr, UnaryOp, Visibility,
};
use std::fmt::Write as _;

fn format_call_args(args: &[CallArg]) -> String {
    args.iter()
        .map(|a| {
            let mode = match a.mode {
                ParamMode::Read => "",
                ParamMode::Edit => "edit ",
                ParamMode::Take => "take ",
            };
            let label = a
                .name
                .as_ref()
                .map(|n| format!("{n}: "))
                .unwrap_or_default();
            format!("{label}{mode}{}", render_expr(&a.expr))
        })
        .collect::<Vec<_>>()
        .join(", ")
}

pub fn render_expr(expr: &Expr) -> String {
    // @sace-calls render_expr_at
    render_expr_at(expr, 0, false)
}

fn needs_grouping_after_minus(expr: &Expr) -> bool {
    match expr {
        // An integer token after a minus is parsed directly as a signed
        // literal. Two adjacent minus signs would start a comment.
        Expr::IntLit(..) | Expr::Unary { op: UnaryOp::Neg, .. } => true,
        Expr::FieldAccess { base, .. }
        | Expr::MethodCall { receiver: base, .. }
        | Expr::Cast { expr: base, .. }
        | Expr::UnitWrap { expr: base, .. } => needs_grouping_after_minus(base),
        _ => false,
    }
}

fn render_expr_at(expr: &Expr, minimum: u8, before_less_than: bool) -> String {
    // @sace-calls needs_grouping_after_minus
    // @sace-calls render_branch_expr
    let precedence = match expr {
        Expr::Binary { op, .. } => binary_precedence(*op),
        Expr::Unary { .. } | Expr::Try { .. } => UNARY_PRECEDENCE,
        Expr::If { .. } | Expr::Match { .. } => 0,
        _ => POSTFIX_PRECEDENCE,
    };
    // After a bare type name in a cast, the parser reads '<' as a
    // generic argument list. Only the rightmost expression can meet it.
    if precedence < minimum
        || (before_less_than && matches!(expr, Expr::Cast { ty: TypeExpr::Named(_), .. }))
    {
        return format!("({})", render_expr(expr));
    }

    let postfix_base = |base| render_expr_at(base, POSTFIX_PRECEDENCE, false);
    let unary_operand = |operand| render_expr_at(operand, UNARY_PRECEDENCE, before_less_than);
    match expr {
        Expr::IntLit(n, _) => n.to_string(),
        Expr::FloatLit(_, raw, _) => raw.clone(),
        Expr::BoolLit(b, _) => b.to_string(),
        Expr::StrLit(s, _) => format!("{s:?}"),
        Expr::Var(v, _) => v.clone(),
        Expr::UnitWrap { expr, unit, .. } => format!("{} {unit}", postfix_base(expr)),
        Expr::Cast { expr, ty, .. } => format!("{} as {ty}", postfix_base(expr)),
        Expr::Unary { op, expr, .. } => match op {
            UnaryOp::Neg if needs_grouping_after_minus(expr) => format!("-({})", render_expr(expr)),
            UnaryOp::Neg => format!("-{}", unary_operand(expr)),
            UnaryOp::Not => format!("not {}", unary_operand(expr)),
            UnaryOp::BitNot => format!("~{}", unary_operand(expr)),
        },
        Expr::Binary { op, lhs, rhs, .. } => {
            // The parser reduces equal precedence on the left. On the right
            // equal precedence requires grouping even for associative operators.
            let lhs = render_expr_at(lhs, precedence, *op == BinOp::Lt);
            let rhs = render_expr_at(rhs, precedence + 1, before_less_than);
            format!("{lhs} {op} {rhs}")
        }
        Expr::FieldAccess { base, field, .. } => format!("{}.{field}", postfix_base(base)),
        Expr::Call { callee, args, type_args, .. } => {
            let a = format_call_args(args);
            format!("{callee}{}({a})", type_list(type_args))
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            let a = format_call_args(args);
            format!("{}.{method}({a})", postfix_base(receiver))
        }
        Expr::Old { expr, .. } => format!("old({})", render_expr(expr)),
        Expr::Try { expr, .. } => format!("try {}", unary_operand(expr)),
        Expr::If { .. } | Expr::Match { .. } => render_branch_expr(expr),
        Expr::ArrayLit { elements, .. } => {
            format!("[{}]", elements.iter().map(render_expr).collect::<Vec<_>>().join(", "))
        }
    }
}

/// Renders an expression-valued `if`/`match` with indentation relative to column 0.
// @sace-calls format_match_arms
fn render_branch_expr(expr: &Expr) -> String {
    let mut out = String::new();
    match expr {
        Expr::If { cond, then_body, else_body, .. } => {
            let _ = writeln!(out, "if {}", render_expr(cond));
            format_if_tail(&mut out, then_body, else_body, 0);
        }
        Expr::Match { scrutinee, arms, .. } => {
            let _ = writeln!(out, "match {}", render_expr(scrutinee));
            format_match_arms(&mut out, arms, 0);
        }
        _ => return render_expr(expr),
    }
    out.push_str("end");
    out
}

fn format_match_arms(out: &mut String, arms: &[MatchArm], indent: usize) {
    let pad = " ".repeat(indent);
    for arm in arms {
        if matches!(arm.pattern, Pattern::Wildcard) {
            let _ = writeln!(out, "{pad}  else");
        } else {
            let pat = format_pattern(&arm.pattern);
            let _ = writeln!(out, "{pad}  case {pat}");
        }
        for s in &arm.body {
            format_stmt(out, s, indent + 4);
        }
    }
}

fn format_pattern(pattern: &Pattern) -> String {
    match pattern {
        Pattern::Wildcard => "_".to_string(),
        Pattern::Variant { name, bindings } if bindings.is_empty() => name.clone(),
        Pattern::Variant { name, bindings } => format!("{name}({})", bindings.join(", ")),
        Pattern::Int(n) => n.to_string(),
        Pattern::Bool(b) => b.to_string(),
    }
}

pub fn format_if_tail(out: &mut String, then_body: &[Stmt], else_body: &[Stmt], indent: usize) {
    let pad = " ".repeat(indent);
    for s in then_body {
        format_stmt(out, s, indent + 2);
    }
    if let [
        Stmt::If {
            cond: elif_cond,
            then_body: elif_then,
            else_body: elif_else,
            ..
        },
    ] = else_body
    {
        let _ = writeln!(out, "{pad}else if {}", render_expr(elif_cond));
        format_if_tail(out, elif_then, elif_else, indent);
    } else if !else_body.is_empty() {
        let _ = writeln!(out, "{pad}else");
        for s in else_body {
            format_stmt(out, s, indent + 2);
        }
    }
}

fn format_stmt(out: &mut String, stmt: &Stmt, indent: usize) {
    // @sace-calls format_match_arms
    let pad = " ".repeat(indent);
    // Multi-line `if`/`match` expressions continue at the statement's indentation.
    let render_expr = |e: &Expr| render_expr(e).replace('\n', &format!("\n{pad}"));
    match stmt {
        Stmt::Let {
            mutable,
            name,
            ty,
            value,
            ..
        } => {
            let m = if *mutable { "mut " } else { "" };
            let t = ty.as_ref().map(|t| format!(": {t}")).unwrap_or_default();
            let _ = writeln!(out, "{pad}let {m}{name}{t} = {}", render_expr(value));
        }
        Stmt::Assign { target, value, .. } => {
            let _ = writeln!(
                out,
                "{pad}{} = {}",
                render_expr(target),
                render_expr(value)
            );
        }
        Stmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let _ = writeln!(out, "{pad}if {}", render_expr(cond));
            format_if_tail(out, then_body, else_body, indent);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::While { cond, body, .. } => {
            let _ = writeln!(out, "{pad}while {}", render_expr(cond));
            for s in body {
                format_stmt(out, s, indent + 2);
            }
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::ForRange { var, start, end, body, .. } => {
            let _ = writeln!(out, "{pad}for {var} in {}..{}", render_expr(start), render_expr(end));
            for s in body {
                format_stmt(out, s, indent + 2);
            }
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::Break(_) => {
            let _ = writeln!(out, "{pad}break");
        }
        Stmt::Continue(_) => {
            let _ = writeln!(out, "{pad}continue");
        }
        Stmt::Match {
            scrutinee, arms, ..
        } => {
            let _ = writeln!(out, "{pad}match {}", render_expr(scrutinee));
            format_match_arms(out, arms, indent);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::Return { value, .. } => match value {
            Some(e) => {
                let _ = writeln!(out, "{pad}return {}", render_expr(e));
            }
            None => {
                let _ = writeln!(out, "{pad}return");
            }
        },
        Stmt::Expr { expr, .. } => {
            let _ = writeln!(out, "{pad}{}", render_expr(expr));
        }
    }
}

/// `<a, b>` for type parameters or arguments; empty when there are none. Written tight
/// against the name so it never reads as a spaced `<` comparison.
fn type_list<T: std::fmt::Display>(items: &[T]) -> String {
    if items.is_empty() {
        return String::new();
    }
    format!("<{}>", items.iter().map(ToString::to_string).collect::<Vec<_>>().join(", "))
}

// @sace-calls type_list
pub fn render_signature(sig: &FnSig) -> String {
    let params: Vec<String> = sig
        .params
        .iter()
        .map(|p| match p.mode {
            ParamMode::Read => format!("{}: {}", p.name, p.ty),
            ParamMode::Edit => format!("edit {}: {}", p.name, p.ty),
            ParamMode::Take => format!("take {}: {}", p.name, p.ty),
        })
        .collect();
    format!(
        "function {}{}({}) returns {} effects {}",
        sig.name,
        type_list(&sig.type_params),
        params.join(", "),
        sig.ret,
        sig.effects
    )
}

/// Renders an item with its `private` prefix and `namespace a.b ... end` wrapper, so a
/// single printed item re-parses with the same scope.
// @sace-calls render_item_body
pub fn render_item(item: &Item) -> String {
    let mut body = render_item_body(item);
    if item.visibility() == Visibility::Private {
        body.insert_str(0, "private ");
    }
    match item.namespace_path() {
        [] => body,
        path => format!("namespace {}\n{body}end\n", path.join(".")),
    }
}

// @sace-calls type_list
fn render_item_body(item: &Item) -> String {
    let mut out = String::new();
    match item {
        Item::Unit(u) => {
            let _ = writeln!(out, "unit {}: {}", u.name, u.base);
        }
        Item::Record(r) => {
            let prefix = if r.is_must { "must record" } else { "record" };
            let _ = writeln!(out, "{prefix} {}{}", r.name, type_list(&r.type_params));
            for f in &r.fields {
                let _ = writeln!(out, "  {}: {}", f.name, f.ty);
            }
            out.push_str("end\n");
        }
        Item::Choice(c) => {
            let _ = writeln!(out, "choice {}{}", c.name, type_list(&c.type_params));
            for v in &c.variants {
                if v.fields.is_empty() {
                    let _ = writeln!(out, "  {}", v.name);
                } else {
                    let fields: Vec<String> = v
                        .fields
                        .iter()
                        .map(|f| format!("{}: {}", f.name, f.ty))
                        .collect();
                    let _ = writeln!(out, "  {}({})", v.name, fields.join(", "));
                }
            }
            out.push_str("end\n");
        }
        Item::Interface(iface) => {
            let _ = writeln!(out, "interface {}", iface.name);
            for m in &iface.methods {
                let _ = writeln!(out, "  {}", render_signature(m));
            }
            out.push_str("end\n");
        }
        Item::Fn(f) => {
            let _ = writeln!(out, "{}", render_signature(&f.sig));
            for c in &f.contracts {
                match c {
                    ContractClause::Requires(e, _) => {
                        let _ = writeln!(out, "  requires {}", render_expr(e));
                    }
                    ContractClause::Ensures(e, _) => {
                        let _ = writeln!(out, "  ensures {}", render_expr(e));
                    }
                }
            }
            out.push_str("do\n");
            for stmt in &f.body {
                format_stmt(&mut out, stmt, 2);
            }
            out.push_str("end\n");
        }
        Item::ExternFn(sig) => {
            let _ = writeln!(out, "extern {}", render_signature(sig));
        }
        Item::Test(t) => {
            let _ = writeln!(out, "test {:?} effects {}", t.name, t.effects);
            out.push_str("do\n");
            for stmt in &t.body {
                format_stmt(&mut out, stmt, 2);
            }
            out.push_str("end\n");
        }
    }
    out
}

pub fn render_module(module: &Module) -> String {
    let mut out = String::new();
    for (i, item) in module.items.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        out.push_str(&render_item(item));
    }
    out
}
