use super::types::{ParamMode, Span, TypeExpr};
use serde::{Deserialize, Serialize};
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

impl fmt::Display for BinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::And => "and",
            Self::Or => "or",
        };
        write!(f, "{s}")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CallArg {
    pub mode: ParamMode,
    pub name: Option<String>,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Expr {
    IntLit(i128, Span),
    FloatLit(f64, String, Span),
    BoolLit(bool, Span),
    StrLit(String, Span),
    Var(String, Span),
    UnitWrap {
        expr: Box<Expr>,
        unit: String,
        span: Span,
    },
    Cast {
        expr: Box<Expr>,
        ty: TypeExpr,
        span: Span,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
        span: Span,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
    FieldAccess {
        base: Box<Expr>,
        field: String,
        span: Span,
    },
    Call {
        callee: String,
        args: Vec<CallArg>,
        span: Span,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<CallArg>,
        span: Span,
    },
    Old {
        expr: Box<Expr>,
        span: Span,
    },
    Try {
        expr: Box<Expr>,
        span: Span,
    },
}

impl Expr {
    pub fn span(&self) -> Span {
        match self {
            Self::IntLit(_, s)
            | Self::FloatLit(_, _, s)
            | Self::BoolLit(_, s)
            | Self::StrLit(_, s)
            | Self::Var(_, s)
            | Self::UnitWrap { span: s, .. }
            | Self::Cast { span: s, .. }
            | Self::Unary { span: s, .. }
            | Self::Binary { span: s, .. }
            | Self::FieldAccess { span: s, .. }
            | Self::Call { span: s, .. }
            | Self::MethodCall { span: s, .. }
            | Self::Old { span: s, .. }
            | Self::Try { span: s, .. } => *s,
        }
    }

    /// Root variable name if this expression is a place (`x`, `x.a`, `x.a.b`).
    pub fn root_var(&self) -> Option<&str> {
        match self {
            Self::Var(name, _) => Some(name.as_str()),
            Self::FieldAccess { base, .. } => base.root_var(),
            _ => None,
        }
    }

    /// Value of a direct or negated integer literal, without evaluating arithmetic.
    #[must_use]
    pub fn integer_literal(&self) -> Option<i128> {
        match self {
            Self::IntLit(value, _) => Some(*value),
            Self::Unary {
                op: UnaryOp::Neg,
                expr,
                ..
            } => match expr.as_ref() {
                Self::IntLit(value, _) => value.checked_neg(),
                _ => None,
            },
            _ => None,
        }
    }

    /// True if this expression consists solely of untyped numeric literals and arithmetic.
    #[must_use]
    pub fn is_untyped_numeric(&self) -> bool {
        match self {
            Self::IntLit(_, _) | Self::FloatLit(_, _, _) => true,
            Self::Unary {
                op: UnaryOp::Neg,
                expr,
                ..
            } => expr.is_untyped_numeric(),
            Self::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem,
                lhs,
                rhs,
                ..
            } => lhs.is_untyped_numeric() && rhs.is_untyped_numeric(),
            _ => false,
        }
    }
}
