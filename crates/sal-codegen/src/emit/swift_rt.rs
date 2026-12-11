//! Swift 6 prelude of the `SAL-MIR` printer: checked integer division, shifts, rotates and
//! indices, one `fatalError` per `TRAP_*` code, UTF-8 text access, the exact `Decimal`
//! helpers, the `SalEq` value equality, and Swift keyword escaping.
//!
//! The generic shift / rotate helpers trap unless `0 <= n < T.bitWidth`, then use the masking
//! `&<<` / `&>>` (arithmetic for signed, logical for unsigned values). `SalEq` exists because
//! Swift's `Array ==` short-circuits on a shared buffer (so `[nan] == itself` at any depth) and
//! `String ==` uses Unicode canonical equivalence (NFC `\u{e9}` == NFD `e\u{301}`), whereas SAL
//! compares IEEE values element-wise and text by UTF-8 bytes on every backend.

#![forbid(unsafe_code)]

use crate::mir::{TRAP_ASSERT, TRAP_BOUNDS, TRAP_CAST, TRAP_CONTRACT, TRAP_DIV_ZERO, TRAP_OVERFLOW};
use std::fmt::Write as _;

/// `name` as a Swift identifier (reserved words are back-quoted).
pub(super) fn swift_ident(name: &str) -> String {
    match name {
        "as" | "associatedtype" | "break" | "case" | "catch" | "class" | "continue"
        | "default" | "defer" | "deinit" | "do" | "else" | "enum" | "extension" | "fallthrough"
        | "false" | "fileprivate" | "for" | "func" | "guard" | "if" | "import" | "in" | "init"
        | "inout" | "internal" | "is" | "let" | "nil" | "open" | "operator" | "precedencegroup"
        | "private" | "protocol" | "public" | "repeat" | "rethrows" | "return" | "self"
        | "Self" | "static" | "struct" | "subscript" | "super" | "switch" | "throw" | "throws"
        | "true" | "try" | "typealias" | "var" | "where" | "while" => format!("`{name}`"),
        _ => name.to_string(),
    }
}

/// Integer, index, shift / rotate and UTF-8 text helpers.
const INT_RT: &str = "\
private func salDiv<T: FixedWidthInteger>(_ a: T, _ b: T) -> T {
    let r = a.dividedReportingOverflow(by: b)
    if r.overflow { preconditionFailure(\"SAL integer division overflow or division by zero\") }
    return r.partialValue
}
private func salRem<T: FixedWidthInteger>(_ a: T, _ b: T) -> T {
    let r = a.remainderReportingOverflow(dividingBy: b)
    if r.overflow { preconditionFailure(\"SAL integer remainder overflow or division by zero\") }
    return r.partialValue
}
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
private func salStrByteAt(_ s: String, _ i: Int64) -> Int64 {
    let bytes = Array(s.utf8)
    guard i >= 0 && i < Int64(bytes.count) else { preconditionFailure(\"SAL string index out of bounds\") }
    return Int64(bytes[Int(i)])
}
private func salStrCmp(_ a: String, _ b: String) -> Int {
    if a.utf8.elementsEqual(b.utf8) { return 0 }
    return a.utf8.lexicographicallyPrecedes(b.utf8) ? -1 : 1
}
";

/// Exact `Decimal` helpers (Foundation `Decimal`, checked against SAL's 34-digit / scale-28 range).
const DECIMAL_RT: &str = "\
private func salCheckDec(_ input: Decimal) -> Decimal {
    var v = input
    if v.isNaN || !v.isFinite { preconditionFailure(\"SAL Decimal overflow\") }
    if v.isZero { return Decimal(0) }
    NSDecimalCompact(&v)
    let scale = v.exponent < 0 ? -v.exponent : 0
    if scale > 28 { preconditionFailure(\"SAL Decimal scale overflow\") }
    let mag = v < 0 ? -v : v
    let scaled = mag * Decimal(sign: .plus, exponent: scale, significand: 1)
    let maxCoeff = Decimal(string: \"9999999999999999999999999999999999\")!
    if scaled.isNaN || scaled > maxCoeff { preconditionFailure(\"SAL Decimal overflow\") }
    return v
}
private func salDecLit(_ s: String) -> Decimal {
    guard let d = Decimal(string: s) else { preconditionFailure(\"invalid SAL Decimal literal\") }
    return salCheckDec(d)
}
private func salDecAdd(_ a: Decimal, _ b: Decimal) -> Decimal {
    var x = a; var y = b; var out = Decimal()
    if NSDecimalAdd(&out, &x, &y, .plain) != .noError { preconditionFailure(\"SAL Decimal add overflow\") }
    return salCheckDec(out)
}
private func salDecSub(_ a: Decimal, _ b: Decimal) -> Decimal {
    var x = a; var y = b; var out = Decimal()
    if NSDecimalSubtract(&out, &x, &y, .plain) != .noError { preconditionFailure(\"SAL Decimal sub overflow\") }
    return salCheckDec(out)
}
private func salDecMul(_ a: Decimal, _ b: Decimal) -> Decimal {
    var x = a; var y = b; var out = Decimal()
    if NSDecimalMultiply(&out, &x, &y, .plain) != .noError { preconditionFailure(\"SAL Decimal mul overflow\") }
    return salCheckDec(out)
}
private func salDecFromScaled(_ m: Int64, _ s: Int64) -> Decimal {
    if s < 0 || s > 28 { preconditionFailure(\"SAL Decimal scale out of range\") }
    let d = Decimal(sign: m < 0 ? .minus : .plus, exponent: -Int(s), significand: Decimal(m.magnitude))
    return salCheckDec(d)
}
private func salDecScale(_ input: Decimal) -> Int64 {
    let v = salCheckDec(input)
    if v.isZero { return 0 }
    return Int64(v.exponent < 0 ? -v.exponent : 0)
}
private func salDecMantissa(_ input: Decimal) -> Int64 {
    let v = salCheckDec(input)
    if v.isZero { return 0 }
    let s = v.exponent < 0 ? -v.exponent : 0
    let scaled = v * Decimal(sign: .plus, exponent: s, significand: 1)
    guard let res = Int64(scaled.description) else { preconditionFailure(\"SAL Decimal mantissa out of Int64\") }
    return res
}
private func salDecToInt<T: FixedWidthInteger>(_ input: Decimal, _ ty: T.Type) -> T {
    var src = salCheckDec(input); var out = Decimal()
    NSDecimalRound(&out, &src, 0, src < 0 ? .up : .down)
    guard let res = T(out.description) else { preconditionFailure(\"SAL Decimal cast out of range\") }
    return res
}
private func salFloatToDec(_ v: Double) -> Decimal {
    guard v.isFinite else { preconditionFailure(\"SAL non-finite float to Decimal\") }
    return salCheckDec(Decimal(v))
}

";

/// The `SalEq` protocol with its scalar / `String` / array conformances.
const SAL_EQ: &str = "\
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

/// `salTrap(code)`: the `fatalError` (a `SIGTRAP` / `SIGILL`, never a clean exit) behind every
/// `TrapIf` of the module, one message per `TRAP_*` code.
fn trap_rt() -> String {
    let mut out = String::from("private func salTrap(_ code: Int) -> Never {\n    switch code {\n");
    for (code, what) in [
        (TRAP_OVERFLOW, "integer overflow"),
        (TRAP_DIV_ZERO, "integer division by zero"),
        (TRAP_CAST, "checked cast out of range"),
        (TRAP_CONTRACT, "contract violation"),
        (TRAP_BOUNDS, "array index out of bounds"),
        (TRAP_ASSERT, "assertion failed"),
    ] {
        let _ = writeln!(out, "    case {code}: fatalError(\"SAL {what}\")");
    }
    out + "    default: fatalError(\"SAL trap\")\n    }\n}\n\n"
}

/// The banner, `import Foundation` (for `Decimal`), the runtime helpers when the module has
/// functions, and `SalEq` when it has functions or types.
// @sace-calls trap_rt
pub(super) fn push_prelude(out: &mut String, has_fn: bool, has_types: bool, uses_dec: bool) {
    out.push_str("// Generated by SAL Stage 0 — Swift 6 checked executable source\n\n");
    if uses_dec {
        out.push_str("import Foundation\n\n");
    }
    if has_fn {
        out.push_str(INT_RT);
        out.push('\n');
        out.push_str(&trap_rt());
        if uses_dec {
            out.push_str(DECIMAL_RT);
        }
    }
    if has_fn || has_types {
        out.push_str(SAL_EQ);
        if uses_dec {
            out.push_str("extension Decimal: SalEqScalar {}\n");
        }
        out.push('\n');
    }
}
