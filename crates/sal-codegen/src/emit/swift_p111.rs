//! Phase 1.1.1 Swift lowering: exact `&` / `|` / `^` / `~`, checked shifts and rotates
//! (generic helpers trap unless `0 <= n < T.bitWidth`, then use the masking `&<<` / `&>>`,
//! which are arithmetic for signed and logical for unsigned values), bounds-checked
//! value-type arrays, `preconditionFailure` assertions and the `SalEq` value equality.

#![forbid(unsafe_code)]

use super::swift_expr::emit_swift_expr;
use super::{TARGET, swift_ident};
use crate::emit::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, CallArg, Expr, Item, Span, TypeExpr};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// Generic runtime helpers appended to the integer runtime.
pub const SWIFT_P111_RT: &str = "\
private func salCount<C: BinaryInteger>(_ n: C, _ bits: Int) -> Int {
    guard n >= 0 && n < bits else { preconditionFailure(\"SAL shift count out of range\") }
    return Int(n)
}
private func salShl<T: FixedWidthInteger, C: BinaryInteger>(_ a: T, _ n: C) -> T { return a &<< salCount(n, T.bitWidth) }
private func salShr<T: FixedWidthInteger, C: BinaryInteger>(_ a: T, _ n: C) -> T { return a &>> salCount(n, T.bitWidth) }
private func salRot<T: FixedWidthInteger, C: BinaryInteger>(_ a: T, _ n: C, left: Bool) -> T {
    let c = salCount(n, T.bitWidth)
    if c == 0 { return a }
    let u = T.Magnitude(truncatingIfNeeded: a)
    let r = left ? (u &<< c) | (u &>> (T.bitWidth - c)) : (u &>> c) | (u &<< (T.bitWidth - c))
    return T(truncatingIfNeeded: r)
}
private func salIdx<C: BinaryInteger>(_ i: C, _ n: Int) -> Int {
    guard i >= 0 && i < n else { preconditionFailure(\"SAL array index out of bounds\") }
    return Int(i)
}
private func salAssert(_ c: Bool) { if !c { preconditionFailure(\"SAL assertion failed\") } }

";

/// SAL value equality. Swift's `Array ==` short-circuits on a shared buffer (so `[nan] == itself`
/// at any nesting depth, and through synthesized `Equatable` record fields) and `String ==`
/// uses Unicode canonical equivalence (NFC `\u{e9}` == NFD `e\u{301}`), whereas SAL compares
/// IEEE values element-wise and text by UTF-8 bytes on every backend.
const SWIFT_SAL_EQ: &str = "\
protocol SalEq { func salEq(_ other: Self) -> Bool }
protocol SalEqScalar: SalEq, Equatable {}
extension SalEqScalar { func salEq(_ other: Self) -> Bool { self == other } }
extension Int8: SalEqScalar {}
extension Int16: SalEqScalar {}
extension Int32: SalEqScalar {}
extension Int64: SalEqScalar {}
extension UInt8: SalEqScalar {}
extension UInt16: SalEqScalar {}
extension UInt32: SalEqScalar {}
extension UInt64: SalEqScalar {}
extension Double: SalEqScalar {}
extension Float: SalEqScalar {}
extension Bool: SalEqScalar {}
extension String: SalEq { func salEq(_ other: String) -> Bool { self.utf8.elementsEqual(other.utf8) } }
extension Array: SalEq where Element: SalEq {
    func salEq(_ other: [Element]) -> Bool { count == other.count && zip(self, other).allSatisfy { $0.salEq($1) } }
}
extension ArraySlice: SalEq where Element: SalEq {
    func salEq(_ other: ArraySlice<Element>) -> Bool { count == other.count && zip(self, other).allSatisfy { $0.salEq($1) } }
}
";

/// The `SalEq` protocol and its scalar / `String` / array conformances (`Decimal` too when
/// Foundation is imported).
pub fn emit_swift_sal_eq_rt(out: &mut String, uses_dec: bool) {
    out.push_str(SWIFT_SAL_EQ);
    if uses_dec {
        out.push_str("extension Decimal: SalEqScalar {}\n");
    }
    out.push('\n');
}

/// The field-wise `SalEq` conformance of a generated `struct` / `enum` (other items: nothing).
pub fn emit_swift_sal_eq_conformance(out: &mut String, item: &Item) {
    let (name, body) = match item {
        Item::Record(r) => {
            let fields: Vec<String> = r.fields.iter().map(|f| swift_ident(&f.name)).map(|f| format!("self.{f}.salEq(other.{f})")).collect();
            let all = if fields.is_empty() { "true".to_string() } else { fields.join(" && ") };
            (&r.name, format!("        return {all}\n"))
        }
        Item::Choice(c) => {
            let mut arms = String::from("        switch (self, other) {\n");
            for v in &c.variants {
                let vname = swift_ident(&v.name);
                if v.fields.is_empty() {
                    let _ = writeln!(arms, "        case (.{vname}, .{vname}): return true");
                    continue;
                }
                let side = |p: &str| (0..v.fields.len()).map(|k| format!("{p}{k}")).collect::<Vec<_>>().join(", ");
                let eqs: Vec<String> = (0..v.fields.len()).map(|k| format!("l{k}.salEq(r{k})")).collect();
                let _ = writeln!(arms, "        case let (.{vname}({}), .{vname}({})): return {}", side("l"), side("r"), eqs.join(" && "));
            }
            if c.variants.len() > 1 {
                arms.push_str("        default: return false\n");
            }
            (&c.name, arms + "        }\n")
        }
        _ => return,
    };
    let ty = swift_ident(name);
    let _ = write!(out, "extension {ty}: SalEq {{\n    func salEq(_ other: {ty}) -> Bool {{\n{body}    }}\n}}\n\n");
}

/// SAL `==` / `!=` through `salEq` (arrays, `String`, records, choices) and `String` ordering
/// by UTF-8 bytes over rendered operands; `None` for operators Swift's own `==` / `<` match.
pub fn swift_value_compare(op: BinOp, ty: Option<&TypeExpr>, l: &str, r: &str, ctx: &EmitContext) -> Option<String> {
    let base = ctx.resolve_base(ty?);
    let text = matches!(base, TypeExpr::Named(n) if n == "String");
    let aggregate = match base {
        TypeExpr::Array { .. } => true,
        TypeExpr::Named(n) => ctx.records.contains_key(n) || ctx.choices.contains_key(n),
        TypeExpr::Generic { .. } => false,
    };
    let lt = |a: &str, b: &str| format!("({a}).utf8.lexicographicallyPrecedes(({b}).utf8)");
    Some(match op {
        BinOp::Eq if text || aggregate => format!("(({l}).salEq({r}))"),
        BinOp::Ne if text || aggregate => format!("(!({l}).salEq({r}))"),
        BinOp::Lt if text => format!("({})", lt(l, r)),
        BinOp::Gt if text => format!("({})", lt(r, l)),
        BinOp::Le if text => format!("(!{})", lt(r, l)),
        BinOp::Ge if text => format!("(!{})", lt(l, r)),
        _ => return None,
    })
}

type Locals = BTreeMap<String, TypeExpr>;

// @sace-calls typed_or
// @sace-calls require_int
pub fn emit_swift_bitwise(
    (op, lhs, rhs): (BinOp, &Expr, &Expr),
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Result<String, EmitError> {
    let ty = ctx
        .binary_operand_type(op, lhs, rhs, expected, locals)
        .ok_or_else(|| unsupported(TARGET, format!("untyped `{op}` operands")))?;
    ctx.require_int(&ty, TARGET, "bitwise operator")?;
    let shift = matches!(op, BinOp::Shl | BinOp::Shr);
    let count_ty = if shift { ctx.typed_or(rhs, &ty, locals) } else { ty.clone() };
    ctx.require_int(&count_ty, TARGET, "shift count")?;
    let l = emit_swift_expr(lhs, Some(&ty), ctx, locals)?;
    let r = emit_swift_expr(rhs, Some(&count_ty), ctx, locals)?;
    Ok(match op {
        BinOp::BitAnd => format!("(({l}) & ({r}))"),
        BinOp::BitOr => format!("(({l}) | ({r}))"),
        BinOp::BitXor => format!("(({l}) ^ ({r}))"),
        BinOp::Shl => format!("salShl({l}, {r})"),
        _ => format!("salShr({l}, {r})"),
    })
}

// @sace-calls require_int
pub fn emit_swift_bit_not(
    inner: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Result<String, EmitError> {
    let hint = if inner.is_untyped_numeric() { expected.cloned() } else { None };
    let ty = hint
        .or_else(|| ctx.infer_expr_type(inner, locals))
        .ok_or_else(|| unsupported(TARGET, "untyped `~` operand"))?;
    ctx.require_int(&ty, TARGET, "`~`")?;
    Ok(format!("(~({}))", emit_swift_expr(inner, Some(&ty), ctx, locals)?))
}

// @sace-calls array_parts
// @sace-calls infer_array_lit
pub fn emit_swift_array_lit(
    elements: &[Expr],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Result<String, EmitError> {
    let ty = expected
        .filter(|t| ctx.array_parts(t).is_some())
        .cloned()
        .or_else(|| ctx.infer_array_lit(elements, locals))
        .ok_or_else(|| unsupported(TARGET, "untyped array literal"))?;
    let (elem, size) = ctx.array_parts(&ty).ok_or_else(|| unsupported(TARGET, "array literal type"))?;
    if size != elements.len() {
        return Err(unsupported(TARGET, "array literal length mismatch"));
    }
    let vals: Result<Vec<String>, EmitError> =
        elements.iter().map(|e| emit_swift_expr(e, Some(&elem), ctx, locals)).collect();
    Ok(format!("[{}]", vals?.join(", ")))
}

/// `rotateLeft` / `rotateRight`, `arrayGet` / `arraySet` and `assert` / `assertEq`.
// @sace-calls typed_or
// @sace-calls rotate_type
// @sace-calls require_int
// @sace-calls array_parts
pub fn emit_swift_p111_call(
    callee: &str,
    args: &[CallArg],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &Locals,
) -> Option<Result<String, EmitError>> {
    // @sace-calls emit_view_call
    if let Some(res) = crate::emit::p112_views::emit_view_call(TARGET, callee, args, ctx, locals, &mut |e, t, _| emit_swift_expr(e, t, ctx, locals)) {
        return Some(res);
    }
    let int = TypeExpr::named("Int");
    let run = || -> Result<String, EmitError> {
        match (callee, args) {
            ("rotateLeft" | "rotateRight", [value, count]) => {
                let ty = ctx.rotate_type(&value.expr, expected, locals);
                let count_ty = ctx.typed_or(&count.expr, &ty, locals);
                ctx.require_int(&ty, TARGET, callee)?;
                ctx.require_int(&count_ty, TARGET, callee)?;
                let v = emit_swift_expr(&value.expr, Some(&ty), ctx, locals)?;
                let n = emit_swift_expr(&count.expr, Some(&count_ty), ctx, locals)?;
                Ok(format!("salRot({v}, {n}, left: {})", callee == "rotateLeft"))
            }
            ("arrayGet" | "arraySet", [arr, index, rest @ ..]) => {
                let arr_ty = ctx
                    .infer_expr_type(&arr.expr, locals)
                    .ok_or_else(|| unsupported(TARGET, format!("{callee} on unknown type")))?;
                let (elem, size) = ctx.array_parts(&arr_ty).ok_or_else(|| unsupported(TARGET, format!("{callee} on non-Array")))?;
                let index_ty = ctx.typed_or(&index.expr, &int, locals);
                ctx.require_int(&index_ty, TARGET, "array index")?;
                let place = emit_swift_expr(&arr.expr, None, ctx, locals)?;
                let slot = format!("{place}[salIdx({}, {size})]", emit_swift_expr(&index.expr, Some(&index_ty), ctx, locals)?);
                match rest.first() {
                    Some(value) => Ok(format!("{slot} = {}", emit_swift_expr(&value.expr, Some(&elem), ctx, locals)?)),
                    None => Ok(format!("({slot})")),
                }
            }
            ("assert" | "assertEq", [first, rest @ ..]) => {
                let cond = match rest {
                    [second] => {
                        let (lhs, rhs) = (Box::new(first.expr.clone()), Box::new(second.expr.clone()));
                        Expr::Binary { op: BinOp::Eq, lhs, rhs, span: Span::default() }
                    }
                    _ => first.expr.clone(),
                };
                Ok(format!("salAssert({})", emit_swift_expr(&cond, Some(&TypeExpr::named("Bool")), ctx, locals)?))
            }
            _ => Err(unsupported(TARGET, format!("call to `{callee}`"))),
        }
    };
    let builtin = ["rotateLeft", "rotateRight", "arrayGet", "arraySet", "assert", "assertEq"];
    builtin.contains(&callee).then(run)
}
