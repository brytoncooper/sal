//! Phase 1.1.2 zero-copy `Slice<T>` views over fixed-size arrays for the C11, Rust, Swift,
//! Kotlin and JavaScript emitters (WGSL / Structured Text reject views in [`super::p112::gate`]).
//!
//! Each target maps a view onto its native borrowed range, and every operation is bounds
//! checked exactly like the native backends (`subSlice` traps unless `0 <= lo <= hi <= len`,
//! `sliceGet` traps unless `0 <= i < len`):
//! * C11: a per-element `struct { const T *base; int64_t len; }` with inline helpers;
//! * Rust: `&[T]`; Swift: `ArraySlice<T>` (indices offset by `startIndex`);
//! * Kotlin: the `List<T>` view of `Array.asList()` / `subList`;
//! * JavaScript: `{ b, o, n }` (backing array, offset, length).

#![forbid(unsafe_code)]

use super::common::{EmitContext, unsupported};
use super::EmitError;
use super::p111_walk::Node;
use sal_core::ast::{CallArg, Expr, Item, TypeExpr};
use std::collections::BTreeMap;

/// Emits one operand: `(expr, expected type, whether a borrowed place is wanted)`.
pub(super) type EmitOperand<'a> = dyn FnMut(&Expr, Option<&TypeExpr>, bool) -> Result<String, EmitError> + 'a;

/// The slice builtins every view-capable emitter lowers.
pub(super) const VIEW_CALLS: [&str; 4] = ["asSlice", "subSlice", "sliceGet", "sliceLength"];

/// UTF-8 text builtins monomorphization emits for `String` `==`, ordering and `hash`; the
/// Rust / Swift / Kotlin / JavaScript emitters lower them next to the views.
pub(super) const TEXT_CALLS: [&str; 3] = ["stringEquals", "stringLength", "stringByteAt"];

/// Fails closed unless `asSlice` borrows a variable or field (`x`, `x.a`), exactly the operands
/// the checker admits: a view over an rvalue array would dangle once its C11 compound literal's
/// block ends, or drop a Rust temporary while borrowed (`E0716`) when assigned inside a branch.
pub(super) fn require_view_place(target: &'static str, array: &Expr) -> Result<(), EmitError> {
    if array.root_var().is_some() {
        return Ok(());
    }
    Err(unsupported(target, "`asSlice` over a temporary array (bind it with `let` and borrow the variable)"))
}

/// True for a slice or text builtin handled by [`emit_view_call`].
pub(super) fn is_view_or_text(callee: &str) -> bool {
    VIEW_CALLS.contains(&callee) || TEXT_CALLS.contains(&callee)
}

/// Rust view helpers (they diverge through the emitted `sal_trap`).
pub(super) const RUST_VIEWS: &str = "fn sal_slice_sub<T>(s: &[T], lo: i64, hi: i64) -> &[T] {\n\
    match (<usize as std::convert::TryFrom<i64>>::try_from(lo), <usize as std::convert::TryFrom<i64>>::try_from(hi)) {\n\
        (Ok(l), Ok(h)) if l <= h && h <= s.len() => &s[l..h],\n\
        _ => sal_trap(\"sal: subSlice bounds out of range\"),\n\
    }\n}\n\
fn sal_slice_get<T: Clone>(s: &[T], i: i64) -> T {\n\
    match <usize as std::convert::TryFrom<i64>>::try_from(i).ok().and_then(|k| s.get(k)) {\n\
        Some(v) => v.clone(),\n\
        None => sal_trap(\"sal: slice index out of bounds\"),\n\
    }\n}\n";

const SWIFT_VIEWS: &str = "\nfunc salSubSlice<T>(_ s: ArraySlice<T>, _ lo: Int64, _ hi: Int64) -> ArraySlice<T> {\n\
    guard lo >= 0, lo <= hi, hi <= Int64(s.count) else { fatalError(\"SAL subSlice bounds out of range\") }\n\
    return s[(s.startIndex + Int(lo))..<(s.startIndex + Int(hi))]\n}\n\n\
func salSliceGet<T>(_ s: ArraySlice<T>, _ i: Int64) -> T {\n\
    guard i >= 0, i < Int64(s.count) else { fatalError(\"SAL slice index out of bounds\") }\n\
    return s[s.startIndex + Int(i)]\n}\n";

const KOTLIN_VIEWS: &str = "\nfun <T> salSubSlice(s: List<T>, lo: Long, hi: Long): List<T> {\n\
    if (lo < 0L || hi < lo || hi > s.size.toLong()) throw IndexOutOfBoundsException(\"SAL subSlice bounds out of range\")\n\
    return s.subList(lo.toInt(), hi.toInt())\n}\n\n\
fun <T> salSliceGet(s: List<T>, i: Long): T {\n\
    if (i < 0L || i >= s.size.toLong()) throw IndexOutOfBoundsException(\"SAL slice index out of bounds\")\n\
    return s[i.toInt()]\n}\n";

const JS_VIEWS: &str = "\nfunction salSlice(b) { return { b, o: 0, n: b.length }; }\n\
function salSubSlice(s, lo, hi) {\n\
  const l = Number(lo), h = Number(hi);\n\
  if (!(l >= 0 && l <= h && h <= s.n)) throw new RangeError('SAL subSlice bounds out of range');\n\
  return { b: s.b, o: s.o + l, n: h - l };\n}\n\
function salSliceGet(s, i) {\n\
  const k = Number(i);\n\
  if (!(k >= 0 && k < s.n)) throw new RangeError('SAL slice index out of bounds');\n\
  return s.b[s.o + k];\n}\n\
function salUtf8(s) { return new TextEncoder().encode(s); }\n";

/// True when any function body or contract calls a slice or text builtin.
// @sace-calls is_view_or_text
// @sace-calls walk_fn
pub(super) fn uses_views(items: &[&Item]) -> bool {
    let mut found = false;
    for item in items {
        if let Item::Fn(f) = item {
            super::p112::walk_fn(f, &mut |node| {
                found |= matches!(node, Node::Expr(Expr::Call { callee, .. }) if is_view_or_text(callee));
            });
        }
    }
    found
}

/// `code` plus the Swift / Kotlin / JavaScript view helpers when `uses` (C11 and Rust register
/// theirs with their own helper sets).
pub(super) fn attach_view_helpers(target: &str, code: String, uses: bool) -> String {
    let helpers = match target {
        "swift" => SWIFT_VIEWS,
        "kotlin" => KOTLIN_VIEWS,
        "js" => JS_VIEWS,
        _ => "",
    };
    if uses { code + helpers } else { code }
}

/// The native view type over `elem` (already rendered for `target`).
pub(super) fn view_type(target: &str, elem: &str) -> String {
    match target {
        "rust" => format!("&[{elem}]"),
        "swift" => format!("ArraySlice<{elem}>"),
        "kotlin" => format!("List<{elem}>"),
        _ => elem.to_string(),
    }
}

/// A view builtin over rendered operands (`ops`: the array for `asSlice`, else the view then
/// its integer operands); C11 names its per-element helpers after `c_slice`.
pub(super) fn render_view(target: &str, callee: &str, ops: &[String], c_slice: &str, len: usize) -> Option<String> {
    let wide = |x: &String| match target {
        "rust" => format!("(({x}) as i64)"),
        "swift" => format!("Int64({x})"),
        "kotlin" => format!("({x}).toLong()"),
        "c" => format!("(int64_t)({x})"),
        _ => x.clone(),
    };
    let (sub, get) = match target {
        "rust" => ("sal_slice_sub".to_string(), "sal_slice_get".to_string()),
        "c" => (format!("{c_slice}_sub"), format!("{c_slice}_get")),
        _ => ("salSubSlice".to_string(), "salSliceGet".to_string()),
    };
    Some(match (callee, ops) {
        ("asSlice", [a]) => match target {
            "rust" => format!("&({a})[..]"),
            "swift" => format!("({a})[...]"),
            "kotlin" => format!("({a}).asList()"),
            "c" => format!("(({c_slice}){{ ({a}), {len} }})"),
            _ => format!("salSlice({a})"),
        },
        ("subSlice", [s, lo, hi]) => format!("{sub}({s}, {}, {})", wide(lo), wide(hi)),
        ("sliceGet", [s, i]) => format!("{get}({s}, {})", wide(i)),
        ("sliceLength", [s]) => match target {
            "rust" => format!("(({s}).len() as i64)"),
            "swift" => format!("Int64(({s}).count)"),
            "kotlin" => format!("({s}).size.toLong()"),
            "c" => format!("(({s}).len)"),
            _ => format!("BigInt(({s}).n)"),
        },
        _ => return None,
    })
}

fn int_ty() -> TypeExpr {
    TypeExpr::named("Int")
}

/// `stringEquals` / `stringLength` / `stringByteAt` (UTF-8 bytes, bounds-checked through the
/// view helpers) over rendered operands.
fn render_text(target: &str, callee: &str, ops: &[String]) -> Option<String> {
    Some(match (target, callee, ops) {
        ("js", "stringEquals", [a, b]) => format!("(({a}) === ({b}))"),
        ("swift", "stringEquals", [a, b]) => format!("(({a}).utf8.elementsEqual(({b}).utf8))"),
        (_, "stringEquals", [a, b]) => format!("(({a}) == ({b}))"),
        ("rust", "stringLength", [s]) => format!("(({s}).len() as i64)"),
        ("swift", "stringLength", [s]) => format!("Int64(({s}).utf8.count)"),
        ("kotlin", "stringLength", [s]) => format!("({s}).toByteArray(Charsets.UTF_8).size.toLong()"),
        ("js", "stringLength", [s]) => format!("BigInt(salUtf8({s}).length)"),
        ("rust", "stringByteAt", [s, i]) => format!("i64::from(sal_slice_get(({s}).as_bytes(), ({i}) as i64))"),
        ("swift", "stringByteAt", [s, i]) => format!("Int64(salSliceGet(ArraySlice(Array(({s}).utf8)), Int64({i})))"),
        ("kotlin", "stringByteAt", [s, i]) => format!("(salSliceGet(({s}).toByteArray(Charsets.UTF_8).asList(), ({i}).toLong()).toLong() and 0xFFL)"),
        ("js", "stringByteAt", [s, i]) => format!("BigInt(salSliceGet(salSlice(salUtf8({s})), {i}))"),
        _ => return None,
    })
}

/// A slice builtin for the Rust / Swift / Kotlin / JavaScript emitters (`None` for any other
/// callee): the view operand first, then integer operands typed as `Int` when untyped.
// @sace-calls int_ty
// @sace-calls render_text
// @sace-calls render_view
// @sace-calls array_parts
// @sace-calls typed_or
// @sace-calls require_int
// @sace-calls require_view_place
pub(super) fn emit_view_call(
    target: &'static str,
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
    emit: &mut EmitOperand<'_>,
) -> Option<Result<String, EmitError>> {
    if TEXT_CALLS.contains(&callee) {
        let (text, int) = (TypeExpr::named("String"), int_ty());
        let ops: Result<Vec<String>, EmitError> = args
            .iter()
            .enumerate()
            .map(|(k, a)| emit(&a.expr, Some(if callee == "stringByteAt" && k == 1 { &int } else { &text }), false))
            .collect();
        return Some(ops.and_then(|ops| {
            render_text(target, callee, &ops).ok_or_else(|| unsupported(target, format!("`{callee}` with {} operand(s)", args.len())))
        }));
    }
    if !VIEW_CALLS.contains(&callee) {
        return None;
    }
    let int = int_ty();
    let mut run = || -> Result<String, EmitError> {
        let mut ops = Vec::with_capacity(args.len());
        for (k, arg) in args.iter().enumerate() {
            if k > 0 {
                let ty = ctx.typed_or(&arg.expr, &int, locals);
                ctx.require_int(&ty, target, "slice index")?;
                ops.push(emit(&arg.expr, Some(&ty), false)?);
            } else if callee == "asSlice" {
                require_view_place(target, &arg.expr)?;
                if ctx.infer_expr_type(&arg.expr, locals).and_then(|t| ctx.array_parts(&t)).is_none() {
                    return Err(unsupported(target, "`asSlice` over a non-Array (List-backed views need the SAL heap runtime)"));
                }
                ops.push(emit(&arg.expr, None, true)?);
            } else {
                ops.push(emit(&arg.expr, None, false)?);
            }
        }
        render_view(target, callee, &ops, "", 0).ok_or_else(|| unsupported(target, format!("`{callee}` with {} operand(s)", args.len())))
    };
    Some(run())
}
