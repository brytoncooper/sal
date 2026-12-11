//! JavaScript (ES2022) runtime preamble and spelling helpers for the `SAL-MIR` printer. Every
//! SAL integer is an exact `BigInt` checked against its width (`salChk`), `Decimal` is an
//! exact normalized `{ m, s }` Decimal128, records / choices / arrays are plain objects and
//! arrays with value semantics (`salClone` on copy, `salAssignObj` through `edit`; `salEq`
//! compares `Slice` views tagged by `salTagSlice` element-wise), `String` order is unsigned
//! UTF-8 (`salStrCmp`), `decimalFromScaled` keeps its scale like the native runtime, and every
//! `TrapIf` code throws through `salTrap` (`RangeError`, or `Error` for contracts / asserts).

#![forbid(unsafe_code)]

use super::super::EmitError;
use super::super::common::unsupported;
use super::super::mir_common::mir_ident_mangle;
use sal_core::numeric::{Decimal128, IntWidth};
use std::fmt::Write as _;

pub(super) const TARGET: &str = "js";

const JS_INT_AND_MVS_PREAMBLE: &str = "\
function salChk(v, min, max) {
  if (v < min || v > max) throw new RangeError(\"SAL integer overflow\");
  return v;
}
function salAdd(a, b, min, max) { return salChk(a + b, min, max); }
function salSub(a, b, min, max) { return salChk(a - b, min, max); }
function salMul(a, b, min, max) { return salChk(a * b, min, max); }
function salDiv(a, b, min, max) {
  if (b === 0n) throw new RangeError(\"SAL division by zero\");
  return salChk(a / b, min, max);
}
function salRem(a, b, min, max) {
  if (b === 0n) throw new RangeError(\"SAL division by zero\");
  if (min < 0n && a === min && b === -1n) throw new RangeError(\"SAL integer overflow\");
  return salChk(a % b, min, max);
}
function salNeg(a, min, max) { return salChk(-a, min, max); }
function salCastInt(v, min, max) { return salChk(v, min, max); }
function salFloatToInt(v, min, max) {
  if (!Number.isFinite(v)) throw new RangeError(\"SAL float-to-int out of range\");
  return salChk(BigInt(Math.trunc(v)), min, max);
}
function salClone(v) {
  if (v === null || typeof v !== \"object\") return v;
  if (Array.isArray(v)) return v.map(salClone);
  const out = {};
  for (const k of Object.keys(v)) out[k] = salClone(v[k]);
  return out;
}
function salAssignObj(dst, src) {
  if (dst === src) return;
  for (const k of Object.keys(dst)) delete dst[k];
  Object.assign(dst, salClone(src));
}
const SAL_SLICE = Symbol(\"salSlice\");
function salTagSlice(s) { s[SAL_SLICE] = true; return s; }
function salStrCmp(a, b) {
  if (a === b) return 0;
  const x = new TextEncoder().encode(a), y = new TextEncoder().encode(b);
  const n = Math.min(x.length, y.length);
  for (let i = 0; i < n; i++) if (x[i] !== y[i]) return x[i] - y[i];
  return x.length - y.length;
}
function salEq(a, b) {
  if (a === null || b === null || typeof a !== \"object\" || typeof b !== \"object\") return a === b;
  if (a[SAL_SLICE] || b[SAL_SLICE]) {
    if (!a[SAL_SLICE] || !b[SAL_SLICE] || a.n !== b.n) return false;
    for (let i = 0; i < a.n; i++) if (!salEq(a.b[a.o + i], b.b[b.o + i])) return false;
    return true;
  }
  const ka = Object.keys(a), kb = Object.keys(b);
  if (ka.length !== kb.length) return false;
  for (const k of ka) {
    if (!Object.prototype.hasOwnProperty.call(b, k) || !salEq(a[k], b[k])) return false;
  }
  return true;
}
function salWrap(v, bits, signed) { return signed ? BigInt.asIntN(bits, v) : BigInt.asUintN(bits, v); }
function salCount(n, bits) {
  if (n < 0n || n >= BigInt(bits)) throw new RangeError(\"SAL shift count out of range\");
  return n;
}
function salShl(a, n, bits, signed) { return salWrap(a << salCount(n, bits), bits, signed); }
function salShr(a, n, bits) { return a >> salCount(n, bits); }
function salRot(a, n, bits, signed, left) {
  const c = salCount(n, bits), b = BigInt(bits), u = BigInt.asUintN(bits, a);
  const r = left ? (u << c) | (u >> ((b - c) % b)) : (u >> c) | (u << ((b - c) % b));
  return salWrap(r, bits, signed);
}
function salIndex(i, n) {
  if (i < 0n || i >= BigInt(n)) throw new RangeError(\"SAL array index out of bounds\");
  return Number(i);
}
function salSet(a, i, v, n) { a[salIndex(i, n)] = v; }
const SAL_TRAPS = [\"\", \"SAL integer overflow\", \"SAL division by zero\", \"SAL cast out of range\",
  \"SAL contract violation\", \"SAL array index out of bounds\", \"SAL assertion failed\"];
function salTrap(code) {
  const msg = SAL_TRAPS[code] || \"SAL trap\";
  throw code === 4 || code === 6 ? new Error(msg) : new RangeError(msg);
}
function salExtern(name) {
  const f = Object.hasOwn(globalThis, name) ? globalThis[name] : undefined;
  if (typeof f !== \"function\") throw new Error(\"SAL extern `\" + name + \"` is not provided by the host\");
  return f;
}
";

const JS_DECIMAL_PREAMBLE: &str = "\
const SAL_DEC_MAX_COEFF = 9999999999999999999999999999999999n;
const SAL_DEC_MAX_SCALE = 28;
function salDecMk(m, s) {
  if (m === 0n) return { m: 0n, s: 0 };
  while (s > 0 && m % 10n === 0n) { m /= 10n; s -= 1; }
  if (s < 0 || s > SAL_DEC_MAX_SCALE) throw new RangeError(\"SAL decimal scale overflow\");
  const abs = m < 0n ? -m : m;
  if (abs > SAL_DEC_MAX_COEFF) throw new RangeError(\"SAL decimal overflow\");
  return { m, s };
}
function salDecAdd(a, b) {
  const s = a.s >= b.s ? a.s : b.s;
  return salDecMk(a.m * (10n ** BigInt(s - a.s)) + b.m * (10n ** BigInt(s - b.s)), s);
}
function salDecSub(a, b) { return salDecAdd(a, { m: -b.m, s: b.s }); }
function salDecMul(a, b) { return salDecMk(a.m * b.m, a.s + b.s); }
function salDecNeg(a) { return salDecMk(-a.m, a.s); }
function salDecCmp(a, b) {
  const s = a.s >= b.s ? a.s : b.s;
  const am = a.m * (10n ** BigInt(s - a.s));
  const bm = b.m * (10n ** BigInt(s - b.s));
  return am < bm ? -1 : am > bm ? 1 : 0;
}
function salDecFromInt(v) { return salDecMk(v, 0); }
function salDecFromScaled(m, s) {
  if (s < 0n || s > BigInt(SAL_DEC_MAX_SCALE)) throw new RangeError(\"SAL decimal scale out of range\");
  if ((m < 0n ? -m : m) > SAL_DEC_MAX_COEFF) throw new RangeError(\"SAL decimal overflow\");
  return { m, s: Number(s) };
}
function salDecMantissa(d) { return salChk(d.m, -9223372036854775808n, 9223372036854775807n); }
function salDecParse(str) {
  const m = /^([+-]?)(\\d+)(?:\\.(\\d+))?(?:[eE]([+-]?\\d+))?$/.exec(str.trim());
  if (!m) throw new RangeError(\"SAL invalid decimal: \" + str);
  const frac = m[3] || \"\";
  const exp = m[4] ? Number(m[4]) : 0;
  let digits = BigInt(m[2] + frac);
  if (m[1] === \"-\") digits = -digits;
  let scale = frac.length - exp;
  if (scale < 0) {
    if (-scale > 34 && digits !== 0n) throw new RangeError(\"SAL decimal overflow\");
    digits *= 10n ** BigInt(-scale);
    scale = 0;
  }
  return salDecMk(digits, scale);
}
function salDecFromFloat(v) {
  if (!Number.isFinite(v)) throw new RangeError(\"SAL float-to-decimal out of range\");
  return salDecParse(String(v));
}
function salDecToInt(d, min, max) {
  const trunc = d.s === 0 ? d.m : d.m / (10n ** BigInt(d.s));
  return salChk(trunc, min, max);
}
function salDecToFloat(d) {
  if (d.m === 0n) return 0;
  const neg = d.m < 0n;
  const digits = (neg ? -d.m : d.m).toString();
  let str;
  if (d.s === 0) str = digits;
  else if (digits.length <= d.s) str = \"0.\" + \"0\".repeat(d.s - digits.length) + digits;
  else str = digits.slice(0, digits.length - d.s) + \".\" + digits.slice(digits.length - d.s);
  return Number(neg ? \"-\" + str : str);
}
";

/// The checked-integer / MVS / trap runtime (`has_runtime`) and the Decimal128 runtime.
pub(super) fn emit_js_preamble(out: &mut String, has_runtime: bool, use_decimal: bool) {
    if has_runtime {
        out.push_str(JS_INT_AND_MVS_PREAMBLE);
        out.push('\n');
    }
    if use_decimal {
        out.push_str(JS_DECIMAL_PREAMBLE);
        out.push('\n');
    }
}

/// Strict-mode reserved words plus the globals the emitted code relies on: a SAL name that
/// would shadow one of them is prefixed with `sal_`.
const RESERVED: &[&str] = &[
    "arguments", "await", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do",
    "else", "enum", "eval", "export", "extends", "false", "finally", "for", "function", "if", "implements", "import", "in",
    "instanceof", "interface", "let", "new", "null", "package", "private", "protected", "public", "return", "static",
    "super", "switch", "this", "throw", "true", "try", "typeof", "var", "void", "while", "with", "yield", "undefined",
    "NaN", "Infinity", "globalThis", "Object", "Array", "Number", "BigInt", "Math", "String", "Error", "RangeError",
    "TextEncoder", "Symbol", "SAL_TRAPS", "SAL_SLICE", "SAL_DEC_MAX_COEFF", "SAL_DEC_MAX_SCALE",
];

/// `name` escaped against [`RESERVED`].
pub(super) fn js_ident(name: &str) -> String {
    if RESERVED.contains(&name) { format!("sal_{name}") } else { name.to_string() }
}

/// A `SAL-MIR` local: compiler names (`x.1`, `$t.2`) spell `.` as `$`, which no SAL identifier
/// contains, so they never collide with source names.
// @sace-calls js_ident
pub(super) fn js_local(name: &str) -> String {
    js_ident(&name.replace('.', "$"))
}

/// A function / choice name (`a::b` mangled exactly like the native linkers).
// @sace-calls mir_ident_mangle
// @sace-calls js_ident
pub(super) fn js_global(name: &str) -> String {
    js_ident(&mir_ident_mangle(name))
}

/// The `tag` string of a choice variant (`a::V` mangled like [`js_global`], so namespaced
/// variants spell the same tag in constructors, matches, and the host namespace).
// @sace-calls str_lit
// @sace-calls mir_ident_mangle
pub(super) fn js_tag(variant: &str) -> String {
    str_lit(&mir_ident_mangle(variant))
}

/// The `min, max` `BigInt` bounds of `w`.
pub(super) fn int_bounds_args(w: IntWidth) -> String {
    format!("{}n, {}n", w.min_val(), w.max_val())
}

pub(super) fn int_lit(n: i128) -> String {
    if n < 0 { format!("({n}n)") } else { format!("{n}n") }
}

/// A JS number literal (`Math.fround` keeps `Float32` values single precision).
pub(super) fn float_lit(v: f64, single: bool) -> String {
    let text = if v.is_nan() {
        "NaN".to_string()
    } else if v.is_infinite() {
        if v > 0.0 { "Infinity".to_string() } else { "(-Infinity)".to_string() }
    } else if v.is_sign_negative() {
        format!("({v:?})")
    } else {
        format!("{v:?}")
    };
    if single { format!("Math.fround({text})") } else { text }
}

/// A double-quoted JS string literal; everything outside printable ASCII is `\u{..}`-escaped.
pub(super) fn str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            ' '..='~' => out.push(ch),
            other => {
                let _ = write!(out, "\\u{{{:x}}}", u32::from(other));
            }
        }
    }
    out.push('"');
    out
}

/// An exact, normalized Decimal128 literal `({ m, s })`.
// @sace-calls unsupported
pub(super) fn dec_lit(text: &str) -> Result<String, EmitError> {
    let dec = Decimal128::parse_str(text).map_err(|e| unsupported(TARGET, format!("Decimal literal `{text}`: {e}")))?.normalize();
    Ok(format!("({{ m: {}n, s: {} }})", dec.mantissa(), dec.scale()))
}
