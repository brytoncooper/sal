//! Structured, typed SAL middle IR (`SAL-MIR`).
//!
//! `SAL-MIR` sits between the checked `sal_core` AST and every backend. It keeps structured
//! control flow (`If`, `While`, `Match`) so SSA backends (LLVM IR, Cranelift) and structured
//! backends (WASM, source emitters) can both consume it, and it makes every implicit rule explicit:
//!
//! * every parameter, local, field, and expression carries a resolved [`MirType`] (nominal
//!   `unit` aliases are resolved down to their layout type; `edit`/`read`/`take` modes are kept);
//! * `must` metadata is erased (already verified by `sal-core`);
//! * `requires` / `ensures` / `old(...)` become entry [`MirStmt::TrapIf`] checks, entry `old`
//!   snapshot `Let`s, and exit `TrapIf` checks on every return and fallthrough path;
//! * `--entry` tree-shaking keeps only transitively reachable functions, externs, and types;
//! * namespaced items keep their qualified `a::b::name` (see [`mangle_symbol`] for linking);
//! * `if` / `match` expressions, `&&` / `||` with effectful right operands, and `assert*`
//!   become explicit preamble statements (never evaluating a short-circuited operand);
//! * constant integer/float/bool/bitwise operations are folded without ever folding a trap.

use thiserror::Error;

mod branch;
mod expr;
mod intrinsics;
mod layout;
mod lower;
mod opt;
mod reach;
mod refs;
mod stmt;
mod verify_expr;

pub use opt::{fold_constants, optimize_mir};
pub use reach::{NS_PREFIX, demangle_symbol, extern_symbol, mangle_symbol, retain_reachable_items};
pub use verify::verify_mir;

use sal_core::ast::{BinOp, Module, ParamMode, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// Trap code for checked integer overflow and runtime (`sal_rt_*`) arithmetic errors.
pub const TRAP_OVERFLOW: u8 = 1;

/// Trap code for integer division or remainder by zero (and `MIN / -1`).
pub const TRAP_DIV_ZERO: u8 = 2;

/// Trap code for out-of-range, NaN, or infinite checked casts.
pub const TRAP_CAST: u8 = 3;

/// Trap code for a failed `requires` / `ensures` contract clause.
pub const TRAP_CONTRACT: u8 = 4;

/// Errors raised while lowering or verifying a `SAL-MIR` module.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum MirError {
    #[error("MIR lowering error in `{function}`: {message}")]
    Lower { function: String, message: String },
    #[error("entry function `{0}` not found")]
    EntryNotFound(String),
    #[error("aggregate layout error: {0}")]
    Layout(String),
    #[error("MIR verification error in `{scope}`: {message}")]
    Verify { scope: String, message: String },
}

/// Fully resolved `SAL-MIR` value type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MirType {
    Int(IntWidth),
    Float32,
    Float64,
    Decimal,
    Bool,
    String,
    Bytes,
    /// Opaque 64-bit runtime handle (`List`, `Map`, `Pool`, other generics).
    Handle,
    Unit,
    Record(String),
    Choice(String),
    /// Fixed-size by-reference array: `len` consecutive 8-byte-aligned element slots.
    Array(Box<MirType>, usize),
}

/// Machine storage class of a scalar [`MirType`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarRepr {
    I8,
    I16,
    I32,
    I64,
    F32,
    F64,
}

impl MirType {
    /// `true` for by-reference `Record` / `Choice` / `Array` aggregates.
    #[must_use]
    pub const fn is_aggregate(&self) -> bool {
        matches!(self, Self::Record(_) | Self::Choice(_) | Self::Array(..))
    }

    /// Fixed-width integer width, if this is an `Int8`..`UInt64` type.
    #[must_use]
    pub const fn int_width(&self) -> Option<IntWidth> {
        match self {
            Self::Int(w) => Some(*w),
            _ => None,
        }
    }

    /// Scalar storage class (`None` for aggregates). Bools and handles are 64-bit words.
    #[must_use]
    pub const fn scalar_repr(&self) -> Option<ScalarRepr> {
        match self {
            Self::Int(IntWidth::Int8 | IntWidth::UInt8) => Some(ScalarRepr::I8),
            Self::Int(IntWidth::Int16 | IntWidth::UInt16) => Some(ScalarRepr::I16),
            Self::Int(IntWidth::Int32 | IntWidth::UInt32) => Some(ScalarRepr::I32),
            Self::Float32 => Some(ScalarRepr::F32),
            Self::Float64 => Some(ScalarRepr::F64),
            Self::Record(_) | Self::Choice(_) | Self::Array(..) => None,
            _ => Some(ScalarRepr::I64),
        }
    }

    /// `true` if two types share one storage layout (same aggregate, or same scalar class).
    #[must_use]
    pub fn same_layout(&self, other: &Self) -> bool {
        match (self.scalar_repr(), other.scalar_repr()) {
            (Some(a), Some(b)) => a == b,
            (None, None) => self == other,
            _ => false,
        }
    }
}

/// Typed `SAL-MIR` expression.
#[derive(Debug, Clone, PartialEq)]
pub struct MirExpr {
    pub ty: MirType,
    pub kind: MirExprKind,
}

/// `SAL-MIR` expression forms. Arithmetic is always checked according to the operand type.
#[derive(Debug, Clone, PartialEq)]
pub enum MirExprKind {
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(String),
    /// Exact base-10 `Decimal128` literal text (materialized through the runtime).
    DecLit(String),
    /// All-zero bits of `ty` (default return value on fallthrough).
    Zero,
    Local(String),
    Field { base: Box<MirExpr>, field: String },
    Unary { op: UnaryOp, operand: Box<MirExpr> },
    Binary { op: BinOp, lhs: Box<MirExpr>, rhs: Box<MirExpr> },
    /// Checked conversion of the operand into `ty`.
    Cast(Box<MirExpr>),
    Call { callee: String, args: Vec<MirArg> },
    /// C-ABI runtime builtin (`sal_rt_*`) taking and returning 64-bit words.
    Runtime { symbol: String, args: Vec<MirExpr>, check_error: bool },
    Record { name: String, fields: Vec<(String, MirExpr)> },
    Variant { choice: String, tag: i64, fields: Vec<(String, MirExpr)> },
    /// Fixed-size array literal `[e0, e1, ...]` of type `Array(elem, len)`.
    ArrayLit(Vec<MirExpr>),
    /// Bounds-checked element read (`Int64` / `Int32` / `UInt32` index; traps outside `0..len`).
    ArrayGet { array: Box<MirExpr>, index: Box<MirExpr> },
    /// `rotateLeft` / `rotateRight`; traps when `count` is outside `0..bit_width`.
    Rotate { left: bool, value: Box<MirExpr>, count: Box<MirExpr> },
}

impl MirExpr {
    #[must_use]
    pub const fn new(ty: MirType, kind: MirExprKind) -> Self {
        Self { ty, kind }
    }
}

/// Call argument: a by-value expression or an `edit` place passed by address.
#[derive(Debug, Clone, PartialEq)]
pub enum MirArg {
    Value(MirExpr),
    Place(MirPlace),
}

/// Assignable place rooted at a local: `x`, `x.a`, `x.a.b`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirPlace {
    pub local: String,
    pub fields: Vec<String>,
    pub ty: MirType,
}

/// Structured `SAL-MIR` statement.
#[derive(Debug, Clone, PartialEq)]
pub enum MirStmt {
    Let { name: String, ty: MirType, value: MirExpr },
    Assign { place: MirPlace, value: MirExpr },
    If { cond: MirExpr, then_body: Vec<MirStmt>, else_body: Vec<MirStmt> },
    While { cond: MirExpr, body: Vec<MirStmt> },
    /// `for var in start..end`: bounds evaluated once; `continue` always steps `var`.
    ForRange { var: String, ty: MirType, start: MirExpr, end: MirExpr, body: Vec<MirStmt> },
    /// Exit the innermost `While` / `ForRange`.
    Break,
    /// Continue the innermost `While` (re-test) / `ForRange` (step, then re-test).
    Continue,
    /// Bounds-checked `arraySet(edit place, index, value)`.
    ArraySet { place: MirPlace, index: MirExpr, value: MirExpr },
    Match { scrutinee: MirExpr, arms: Vec<MirArm> },
    /// Trap with `code` (see `TRAP_*`) when `cond` is true.
    TrapIf { cond: MirExpr, code: u8 },
    Return(Option<MirExpr>),
    Expr(MirExpr),
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirArm {
    pub pattern: MirPattern,
    pub body: Vec<MirStmt>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirPattern {
    Wildcard,
    Variant { name: String, tag: i64, bindings: Vec<MirBinding> },
    Int(i128),
    Bool(bool),
}

/// Variant payload field copied into a fresh local when its arm is entered.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirBinding {
    pub local: String,
    pub field: String,
    pub ty: MirType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirParam {
    pub name: String,
    pub ty: MirType,
    pub mode: ParamMode,
}

/// Frame-scoped `Decimal128` handle release policy (matches the Cranelift backends).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirDecFrame {
    Skip,
    ReleaseAll,
    KeepReturn,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirFunction {
    pub name: String,
    pub params: Vec<MirParam>,
    pub ret: MirType,
    /// `effects none`.
    pub pure: bool,
    pub body: Vec<MirStmt>,
    pub dec_frame: MirDecFrame,
    /// `edit` parameters whose decimals must survive this frame's release.
    pub keep_decimals: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirExtern {
    pub name: String,
    pub params: Vec<MirParam>,
    pub ret: MirType,
}

/// Field with its byte offset in the shared 8-byte-slot aggregate layout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirField {
    pub name: String,
    pub ty: MirType,
    pub offset: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirRecord {
    pub name: String,
    pub fields: Vec<MirField>,
    pub size: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirVariant {
    pub name: String,
    pub tag: i64,
    pub fields: Vec<MirField>,
}

/// Tagged union: `i64` tag at offset 0, payload fields after it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirChoice {
    pub name: String,
    pub variants: Vec<MirVariant>,
    pub size: u32,
}

/// A whole lowered SAL module.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct MirModule {
    pub units: BTreeMap<String, MirType>,
    pub records: BTreeMap<String, MirRecord>,
    pub choices: BTreeMap<String, MirChoice>,
    pub externs: Vec<MirExtern>,
    pub functions: Vec<MirFunction>,
}

impl MirModule {
    #[must_use]
    pub fn function(&self, name: &str) -> Option<&MirFunction> {
        self.functions.iter().find(|f| f.name == name)
    }

    #[must_use]
    pub fn extern_fn(&self, name: &str) -> Option<&MirExtern> {
        self.externs.iter().find(|f| f.name == name)
    }

    /// Byte size of an aggregate (8 for every scalar slot; arrays are `len` element slots).
    #[must_use]
    pub fn size_of(&self, ty: &MirType) -> u32 {
        match ty {
            MirType::Record(n) => self.records.get(n).map_or(8, |r| r.size),
            MirType::Choice(n) => self.choices.get(n).map_or(8, |c| c.size),
            MirType::Array(elem, len) => {
                self.size_of(elem).saturating_mul(u32::try_from(*len).unwrap_or(u32::MAX)).max(8)
            }
            _ => 8,
        }
    }

    /// Record field lookup for `ty.field`.
    #[must_use]
    pub fn record_field(&self, ty: &MirType, field: &str) -> Option<&MirField> {
        let MirType::Record(name) = ty else {
            return None;
        };
        self.records.get(name)?.fields.iter().find(|f| f.name == field)
    }

    /// `true` if values of `ty` may hold `Decimal128` handles inline.
    #[must_use]
    pub fn contains_decimal(&self, ty: &MirType) -> bool {
        contains_decimal(ty, &self.records, &self.choices)
    }
}

/// `true` if `ty` stores `Decimal128` handles directly (not inside opaque runtime handles).
pub(crate) fn contains_decimal(
    ty: &MirType,
    records: &BTreeMap<String, MirRecord>,
    choices: &BTreeMap<String, MirChoice>,
) -> bool {
    match ty {
        MirType::Decimal => true,
        MirType::Array(elem, _) => contains_decimal(elem, records, choices),
        MirType::Record(n) => records
            .get(n)
            .is_some_and(|r| r.fields.iter().any(|f| contains_decimal(&f.ty, records, choices))),
        MirType::Choice(n) => choices.get(n).is_some_and(|c| {
            c.variants
                .iter()
                .any(|v| v.fields.iter().any(|f| contains_decimal(&f.ty, records, choices)))
        }),
        _ => false,
    }
}

// @sace-calls lower_module
// @sace-calls verify_mir
// @sace-calls optimize_mir
/// Lower a checked SAL module into `SAL-MIR`, verifying before and after optimization.
///
/// With `entry_filter = Some(entries)`, only functions transitively reachable from `entries`
/// (through bodies and contracts), the externs they call, and the records/choices they
/// mention are kept.
///
/// # Errors
/// Returns [`MirError`] if lowering, tree-shaking, or structural verification fails.
pub fn lower_module_to_mir(
    module: &Module,
    entry_filter: Option<&[&str]>,
) -> Result<MirModule, MirError> {
    let mut mir = lower::lower_module(module, entry_filter)?;
    verify_mir(&mir)?;
    opt::optimize_mir(&mut mir)?;
    Ok(mir)
}

mod verify;
