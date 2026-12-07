mod expr;
mod stmt;
mod types;

pub use expr::{BinOp, CallArg, Expr, UnaryOp};
pub use stmt::{ContractClause, MatchArm, Pattern, Stmt};
pub use types::{EffectSet, Param, ParamMode, Span, TypeExpr};

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Module {
    pub items: Vec<Item>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Item {
    Unit(UnitDecl),
    Record(RecordDecl),
    Choice(ChoiceDecl),
    Interface(InterfaceDecl),
    Fn(FnDecl),
    ExternFn(FnSig),
}

impl Item {
    pub fn name(&self) -> &str {
        match self {
            Self::Unit(u) => &u.name,
            Self::Record(r) => &r.name,
            Self::Choice(c) => &c.name,
            Self::Interface(i) => &i.name,
            Self::Fn(f) => &f.sig.name,
            Self::ExternFn(sig) => &sig.name,
        }
    }

    pub fn kind_name(&self) -> &'static str {
        match self {
            Self::Unit(_) => "unit",
            Self::Record(r) if r.is_must => "must_record",
            Self::Record(_) => "record",
            Self::Choice(_) => "choice",
            Self::Interface(_) => "interface",
            Self::Fn(_) => "fn",
            Self::ExternFn(_) => "extern_fn",
        }
    }

    pub fn namespace(&self) -> &'static str {
        match self {
            Self::Unit(_) | Self::Record(_) | Self::Choice(_) | Self::Interface(_) => "type",
            Self::Fn(_) | Self::ExternFn(_) => "value",
        }
    }

    pub fn span(&self) -> Span {
        match self {
            Self::Unit(u) => u.span,
            Self::Record(r) => r.span,
            Self::Choice(c) => c.span,
            Self::Interface(i) => i.span,
            Self::Fn(f) => f.sig.span,
            Self::ExternFn(sig) => sig.span,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnitDecl {
    pub name: String,
    pub base: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Field {
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RecordDecl {
    pub name: String,
    pub is_must: bool,
    pub fields: Vec<Field>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChoiceVariant {
    pub name: String,
    pub fields: Vec<Field>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChoiceDecl {
    pub name: String,
    pub variants: Vec<ChoiceVariant>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InterfaceDecl {
    pub name: String,
    pub methods: Vec<FnSig>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FnSig {
    pub name: String,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub effects: EffectSet,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FnDecl {
    pub sig: FnSig,
    pub contracts: Vec<ContractClause>,
    pub body: Vec<Stmt>,
}
