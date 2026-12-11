mod expr;
mod stmt;
mod types;

pub use expr::{BinOp, CallArg, Expr, UnaryOp};
pub use stmt::{ContractClause, MatchArm, Pattern, Stmt};
pub use types::{EffectSet, FnParamType, Param, ParamMode, Span, TypeExpr, is_lowercase_ident, is_type_param_name};

use serde::{Deserialize, Serialize};

/// Item visibility across namespaces; items are `public` unless marked `private`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Visibility {
    #[default]
    Public,
    /// Visible only inside the declaring namespace (and namespaces nested in it).
    Private,
}

impl std::fmt::Display for Visibility {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Public => "public",
            Self::Private => "private",
        })
    }
}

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
    /// `test "name" [effects ...] ... end`, run by the interpreter's test runner.
    Test(TestDecl),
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
            Self::Test(t) => &t.name,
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
            Self::Test(_) => "test",
        }
    }

    pub fn namespace(&self) -> &'static str {
        match self {
            Self::Unit(_) | Self::Record(_) | Self::Choice(_) | Self::Interface(_) => "type",
            Self::Fn(_) | Self::ExternFn(_) => "value",
            Self::Test(_) => "test",
        }
    }

    /// Declared visibility; tests are always public.
    #[must_use]
    pub fn visibility(&self) -> Visibility {
        match self {
            Self::Unit(u) => u.visibility,
            Self::Record(r) => r.visibility,
            Self::Choice(c) => c.visibility,
            Self::Interface(i) => i.visibility,
            Self::Fn(f) => f.sig.visibility,
            Self::ExternFn(sig) => sig.visibility,
            Self::Test(_) => Visibility::Public,
        }
    }

    /// Logical namespace segments (`["bank", "core"]`); empty for top-level items.
    #[must_use]
    pub fn namespace_path(&self) -> &[String] {
        match self {
            Self::Unit(u) => &u.namespace,
            Self::Record(r) => &r.namespace,
            Self::Choice(c) => &c.namespace,
            Self::Interface(i) => &i.namespace,
            Self::Fn(f) => &f.sig.namespace,
            Self::ExternFn(sig) => &sig.namespace,
            Self::Test(t) => &t.namespace,
        }
    }

    /// `a::b::name` for namespaced items, the plain name at top level.
    #[must_use]
    pub fn qualified_name(&self) -> String {
        qualify(self.namespace_path(), self.name())
    }

    /// Places the item in `namespace` with `visibility` (the parser's block/prefix scope).
    pub fn set_scope(&mut self, namespace: &[String], visibility: Visibility) {
        let (ns, vis) = match self {
            Self::Unit(u) => (&mut u.namespace, Some(&mut u.visibility)),
            Self::Record(r) => (&mut r.namespace, Some(&mut r.visibility)),
            Self::Choice(c) => (&mut c.namespace, Some(&mut c.visibility)),
            Self::Interface(i) => (&mut i.namespace, Some(&mut i.visibility)),
            Self::Fn(f) => (&mut f.sig.namespace, Some(&mut f.sig.visibility)),
            Self::ExternFn(sig) => (&mut sig.namespace, Some(&mut sig.visibility)),
            Self::Test(t) => (&mut t.namespace, None),
        };
        namespace.clone_into(ns);
        if let Some(vis) = vis {
            *vis = visibility;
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
            Self::Test(t) => t.span,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnitDecl {
    pub name: String,
    pub base: TypeExpr,
    /// Logical namespace path (`namespace a.b ... end`); empty at top level.
    #[serde(default)]
    pub namespace: Vec<String>,
    #[serde(default)]
    pub visibility: Visibility,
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
    /// Gleam-style lowercase opaque type parameters (`record Box<a>`).
    #[serde(default)]
    pub type_params: Vec<String>,
    pub fields: Vec<Field>,
    /// Logical namespace path (`namespace a.b ... end`); empty at top level.
    #[serde(default)]
    pub namespace: Vec<String>,
    #[serde(default)]
    pub visibility: Visibility,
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
    /// Lowercase opaque type parameters (`choice Pair<a, b>`).
    #[serde(default)]
    pub type_params: Vec<String>,
    pub variants: Vec<ChoiceVariant>,
    /// Logical namespace path (`namespace a.b ... end`); empty at top level.
    #[serde(default)]
    pub namespace: Vec<String>,
    #[serde(default)]
    pub visibility: Visibility,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InterfaceDecl {
    pub name: String,
    pub methods: Vec<FnSig>,
    /// Logical namespace path (`namespace a.b ... end`); empty at top level.
    #[serde(default)]
    pub namespace: Vec<String>,
    #[serde(default)]
    pub visibility: Visibility,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FnSig {
    pub name: String,
    /// Lowercase opaque type parameters, explicit (`function f<a>`) or inferred in order of
    /// first appearance in the parameter and return types.
    #[serde(default)]
    pub type_params: Vec<String>,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub effects: EffectSet,
    /// Logical namespace path (`namespace a.b ... end`); empty at top level.
    #[serde(default)]
    pub namespace: Vec<String>,
    #[serde(default)]
    pub visibility: Visibility,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FnDecl {
    pub sig: FnSig,
    pub contracts: Vec<ContractClause>,
    pub body: Vec<Stmt>,
}

/// Joins a namespace path and a symbol name with `::`.
#[must_use]
pub fn qualify(namespace: &[String], name: &str) -> String {
    if namespace.is_empty() {
        name.to_string()
    } else {
        format!("{}::{name}", namespace.join("::"))
    }
}

/// A named test: a parameterless body checked like a function returning `Unit`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TestDecl {
    pub name: String,
    pub effects: EffectSet,
    pub body: Vec<Stmt>,
    /// Logical namespace path (`namespace a.b ... end`); empty at top level.
    #[serde(default)]
    pub namespace: Vec<String>,
    pub span: Span,
}

impl TestDecl {
    /// The test as a zero-parameter function returning `Unit` with the test's effects.
    #[must_use]
    pub fn as_fn(&self) -> FnDecl {
        FnDecl {
            sig: FnSig {
                name: self.name.clone(),
                type_params: Vec::new(),
                params: Vec::new(),
                ret: TypeExpr::unit(),
                effects: self.effects.clone(),
                namespace: self.namespace.clone(),
                visibility: Visibility::Public,
                span: self.span,
            },
            contracts: Vec::new(),
            body: self.body.clone(),
        }
    }
}
