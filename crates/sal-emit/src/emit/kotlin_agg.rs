//! Kotlin aggregates with SAL value semantics. Records are `data class`es and arrays are
//! JVM `Array<T>` references, so every value copy goes through [`kt_copy_value`] /
//! [`kt_copy_paren`], which deep-copy nested arrays and records to any depth. Records and
//! payload variants override `equals` / `hashCode` with the `salEq` runtime (element-wise for
//! arrays, IEEE 754 for floats, `compareTo` for `Decimal`), so array fields compare by value
//! instead of by JVM reference.

#![forbid(unsafe_code)]

use super::{kt_ident, kt_name, kt_type};
use crate::emit::EmitError;
use sal_mir::mir::{MirChoice, MirField, MirRecord, MirType};
use std::fmt::Write as _;

/// Structural equality (arrays and `Slice` lists element-wise) and a hash consistent with it
/// (shared by `==` and `equals`), plus the unsigned UTF-8 byte order of `String`s.
pub const KT_EQ_RT: &str = "\
private fun salEqD(a: Double, b: Double): Boolean = a == b
private fun salEqF(a: Float, b: Float): Boolean = a == b
private fun salEq(a: Any?, b: Any?): Boolean = when {
    a is Array<*> && b is Array<*> -> a.size == b.size && a.indices.all { salEq(a[it], b[it]) }
    a is List<*> && b is List<*> -> a.size == b.size && a.indices.all { salEq(a[it], b[it]) }
    a is ByteArray && b is ByteArray -> a.contentEquals(b)
    a is Double && b is Double -> salEqD(a, b)
    a is Float && b is Float -> salEqF(a, b)
    a is java.math.BigDecimal && b is java.math.BigDecimal -> a.compareTo(b) == 0
    else -> a == b
}
private fun salHash(v: Any?): Int = when (v) {
    is Array<*> -> v.fold(1) { h, e -> 31 * h + salHash(e) }
    is List<*> -> v.fold(1) { h, e -> 31 * h + salHash(e) }
    is ByteArray -> v.contentHashCode()
    is Double -> if (salEqD(v, 0.0)) 0 else v.hashCode()
    is Float -> if (salEqF(v, 0.0f)) 0 else v.hashCode()
    is java.math.BigDecimal -> v.stripTrailingZeros().hashCode()
    else -> v?.hashCode() ?: 0
}
private fun salStrCmp(a: String, b: String): Int {
    val x = a.toByteArray(Charsets.UTF_8)
    val y = b.toByteArray(Charsets.UTF_8)
    for (i in 0 until minOf(x.size, y.size)) {
        val d = (x[i].toInt() and 0xFF) - (y[i].toInt() and 0xFF)
        if (d != 0) return d
    }
    return x.size - y.size
}

";

/// Arrays and records are mutable JVM references: every value copy must clone them.
pub const fn kt_needs_copy(ty: &MirType) -> bool {
    matches!(ty, MirType::Array(..) | MirType::Record(_))
}

/// A deep copy of the `ty` value `rendered` (arrays of arrays / records to any depth).
/// Simple dotted paths are used directly as the receiver; anything else is parenthesized.
// @sace-calls kt_copy_recv
pub fn kt_copy_value(rendered: &str, ty: &MirType) -> String {
    let simple = !rendered.is_empty()
        && rendered.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '`');
    if simple { kt_copy_recv(rendered, ty) } else { kt_copy_paren(rendered, ty) }
}

/// A deep copy of `rendered` always used as a parenthesized receiver: `(x).deepCopy()`.
// @sace-calls kt_copy_recv
pub fn kt_copy_paren(rendered: &str, ty: &MirType) -> String {
    kt_copy_recv(&format!("({rendered})"), ty)
}

/// Deep copy with `recv` already a valid postfix receiver expression.
fn kt_copy_recv(recv: &str, ty: &MirType) -> String {
    match ty {
        MirType::Array(elem, _) if kt_needs_copy(elem) => {
            format!("{recv}.map {{ {} }}.toTypedArray()", kt_copy_value("it", elem))
        }
        MirType::Array(..) => format!("{recv}.copyOf()"),
        MirType::Record(_) => format!("{recv}.deepCopy()"),
        _ => recv.to_string(),
    }
}

/// `equals` / `hashCode` of a class `qual` with `fields`, comparing each field by `salEq`.
fn kt_value_equality(qual: &str, fields: &[MirField], pad: &str) -> String {
    let names: Vec<String> = fields.iter().map(|f| kt_ident(&f.name)).collect();
    let mut eq = format!("other is {qual}");
    for n in &names {
        let _ = write!(eq, " && salEq({n}, other.{n})");
    }
    let hash = if names.is_empty() { "0".to_string() } else { format!("salHash(arrayOf<Any?>({}))", names.join(", ")) };
    format!("{pad}override fun equals(other: Any?): Boolean = {eq}\n{pad}override fun hashCode(): Int = {hash}\n")
}

// @sace-calls kt_value_equality
// @sace-calls kt_copy_value
pub fn emit_kt_record(out: &mut String, r: &MirRecord) -> Result<(), EmitError> {
    let rname = kt_name(&r.name);
    let mut fields = Vec::with_capacity(r.fields.len());
    let mut nested = Vec::new();
    let mut assigns = Vec::with_capacity(r.fields.len());
    for f in &r.fields {
        let ft = kt_type(&f.ty)?;
        let fname = kt_ident(&f.name);
        fields.push(format!("    var {fname}: {ft}"));
        if kt_needs_copy(&f.ty) {
            nested.push(format!("{fname} = {}", kt_copy_value(&fname, &f.ty)));
        }
        assigns.push(format!("        this.{fname} = {}", kt_copy_value(&format!("src.{fname}"), &f.ty)));
    }
    let equality = kt_value_equality(&rname, &r.fields, "    ");
    if fields.is_empty() {
        let _ = writeln!(
            out,
            "class {rname} {{\n    fun deepCopy(): {rname} = {rname}()\n    fun assignFrom(src: {rname}) {{ if (src === this) return }}\n{equality}}}\n",
        );
    } else {
        let _ = writeln!(
            out,
            "data class {rname}(\n{}\n) {{\n    fun deepCopy(): {rname} = copy({})\n    fun assignFrom(src: {rname}) {{\n        if (src === this) return\n{}\n    }}\n{equality}}}\n",
            fields.join(",\n"),
            nested.join(", "),
            assigns.join("\n")
        );
    }
    Ok(())
}

// @sace-calls kt_value_equality
pub fn emit_kt_choice(out: &mut String, c: &MirChoice) -> Result<(), EmitError> {
    let cname = kt_name(&c.name);
    let _ = writeln!(out, "sealed class {cname} {{");
    for v in &c.variants {
        let vname = kt_name(&v.name);
        if v.fields.is_empty() {
            let _ = writeln!(out, "    data object {vname} : {cname}()");
            continue;
        }
        let mut fs = Vec::with_capacity(v.fields.len());
        for f in &v.fields {
            fs.push(format!("val {}: {}", kt_ident(&f.name), kt_type(&f.ty)?));
        }
        let equality = kt_value_equality(&format!("{cname}.{vname}"), &v.fields, "        ");
        let _ = writeln!(out, "    data class {vname}({}) : {cname}() {{\n{equality}    }}", fs.join(", "));
    }
    out.push_str("}\n\n");
    Ok(())
}
