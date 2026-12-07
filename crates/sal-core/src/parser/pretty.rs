use crate::ast::{
    CallArg, ContractClause, Expr, FnSig, Item, Module, ParamMode, Pattern, Stmt, UnaryOp,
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
            format!("{mode}{label}{}", render_expr(&a.expr))
        })
        .collect::<Vec<_>>()
        .join(", ")
}

pub fn render_expr(expr: &Expr) -> String {
    match expr {
        Expr::IntLit(n, _) => n.to_string(),
        Expr::FloatLit(_, raw, _) => raw.clone(),
        Expr::BoolLit(b, _) => b.to_string(),
        Expr::StrLit(s, _) => format!("{s:?}"),
        Expr::Var(v, _) => v.clone(),
        Expr::UnitWrap { expr, unit, .. } => format!("{} {unit}", render_expr(expr)),
        Expr::Cast { expr, ty, .. } => format!("{} as {ty}", render_expr(expr)),
        Expr::Unary { op, expr, .. } => match op {
            UnaryOp::Neg => format!("-{}", render_expr(expr)),
            UnaryOp::Not => format!("not {}", render_expr(expr)),
        },
        Expr::Binary { op, lhs, rhs, .. } => {
            format!("{} {op} {}", render_expr(lhs), render_expr(rhs))
        }
        Expr::FieldAccess { base, field, .. } => format!("{}.{field}", render_expr(base)),
        Expr::Call { callee, args, .. } => {
            let a = format_call_args(args);
            format!("{callee}({a})")
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            let a = format_call_args(args);
            format!("{}.{method}({a})", render_expr(receiver))
        }
        Expr::Old { expr, .. } => format!("old({})", render_expr(expr)),
        Expr::Try { expr, .. } => format!("try {}", render_expr(expr)),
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
    let pad = " ".repeat(indent);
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
        Stmt::Match {
            scrutinee, arms, ..
        } => {
            let _ = writeln!(out, "{pad}match {}", render_expr(scrutinee));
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
        "function {}({}) returns {} effects {}",
        sig.name,
        params.join(", "),
        sig.ret,
        sig.effects
    )
}

pub fn render_item(item: &Item) -> String {
    let mut out = String::new();
    match item {
        Item::Unit(u) => {
            let _ = writeln!(out, "unit {}: {}", u.name, u.base);
        }
        Item::Record(r) => {
            let prefix = if r.is_must { "must record" } else { "record" };
            let _ = writeln!(out, "{prefix} {}", r.name);
            for f in &r.fields {
                let _ = writeln!(out, "  {}: {}", f.name, f.ty);
            }
            out.push_str("end\n");
        }
        Item::Choice(c) => {
            let _ = writeln!(out, "choice {}", c.name);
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
