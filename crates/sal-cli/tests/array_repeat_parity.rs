//! `[value; count]` repeated array literals and the `arraySet` copy-out aliasing rule.
//!
//! The value is evaluated exactly once (an `edit`-ing call bumps its counter once) and
//! copied into every slot; plain data only. LLVM fills an all-zero literal with one `memset`
//! and any other uniform literal with one loop. `arraySet(edit s.counts, i,
//! arrayGet(s.counts, i) + 1)` is accepted because the index and value are copied out before
//! the store; nested `edit`s and handle-holding elements still alias. Every case runs on the
//! JIT, LLVM `-O3` / `-Oz`, AOT, WASM and Lean.

mod backend_parity;

use backend_parity::{Case, run_all_backends};

const REPEAT_SAL: &str = "\
record Mark\n  marked: Bool\n  weight: Int\nend\n\
record Stats\n  counts: Array<Int, 128>\n  total: Int\nend\n\
function sumAll(xs: Array<Int, 128>) returns Int\n  var total = 0\n  for i in 0..128\n    total = total + arrayGet(xs, i)\n  end\n  return total\nend\n\
function zeros(i: Int) returns Int\n  requires i >= 0 and i < 128\n  var xs = [0; 128]\n  arraySet(edit xs, i, i + 1)\n  return sumAll(xs) * 1000 + arrayGet(xs, 127)\nend\n\
function bump(edit s: Stats, i: Int)\n  requires i >= 0 and i < 128\n  arraySet(edit s.counts, i, arrayGet(s.counts, i) + 1)\n  s.total = s.total + 1\nend\n\
function histogram(n: Int) returns Int\n  requires n >= 0 and n < 10000\n  var s = Stats(counts: [0; 128], total: 0)\n  for k in 0..n\n    bump(edit s, (k * 37) % 128)\n  end\n  return arrayGet(s.counts, 0) * 1000000 + arrayGet(s.counts, 37) * 1000 + s.total\nend\n\
function bumpLocal(n: Int) returns Int\n  requires n >= 0 and n < 1000\n  var a = [n; 8]\n  for i in 0..8\n    arraySet(edit a, i, arrayGet(a, i) + i)\n  end\n  arraySet(edit a, arrayGet(a, 0) % 8, 0)\n  return arrayGet(a, 7) * 100 + arrayGet(a, n % 8)\nend\n\
function marks(w: Int) returns Int\n  requires w >= -1000 and w <= 1000\n  var ms = [Mark(marked: true, weight: w); 8]\n  arraySet(edit ms, 3, Mark(marked: false, weight: 1))\n  var total = 0\n  for i in 0..8\n    let m = arrayGet(ms, i)\n    if m.marked\n      total = total + m.weight\n    end\n  end\n  return total\nend\n\
function flags(i: Int) returns Int\n  requires i >= 0 and i < 16\n  var fs = [false; 16]\n  arraySet(edit fs, i, true)\n  var on = 0\n  for k in 0..16\n    if arrayGet(fs, k)\n      on = on + k + 1\n    end\n  end\n  return on\nend\n\
function tick(edit c: Int) returns Int\n  c = c + 1\n  return c * 10\nend\n\
function once(n: Int) returns Int\n  requires n >= 0 and n < 1000\n  var c = n\n  let xs = [tick(edit c); 4]\n  return c * 1000 + arrayGet(xs, 0) + arrayGet(xs, 3)\nend\n\
function nested(x: Int) returns Int\n  requires x >= -1000 and x <= 1000\n  var grid = [[x; 3]; 2]\n  var row = arrayGet(grid, 1)\n  arraySet(edit row, 2, 7)\n  arraySet(edit grid, 1, row)\n  return arrayGet(arrayGet(grid, 0), 2) * 100 + arrayGet(arrayGet(grid, 1), 2)\nend\n\
function narrow(x: Int) returns Int\n  requires x >= 0 and x < 100\n  let bytes: Array<UInt8, 32> = [x as UInt8; 32]\n  let one = [x; 1]\n  return (arrayGet(bytes, 31) as Int) * 32 + arrayGet(one, 0)\nend\n";

fn cases() -> Vec<Case> {
    let mut out: Vec<Case> = Vec::new();
    for i in [0_i64, 1, 64, 126, 127] {
        let last = if i == 127 { 128 } else { 0 };
        out.push(("zeros", vec![i], (i + 1) * 1000 + last));
    }
    for n in [0_i64, 1, 128, 129, 1000] {
        let at = |slot: i64| (0..n).filter(|k| (k * 37) % 128 == slot).count() as i64;
        out.push(("histogram", vec![n], at(0) * 1_000_000 + at(37) * 1000 + n));
    }
    for n in [0_i64, 3, 5, 999] {
        let mut a: Vec<i64> = (0..8).map(|i| n + i).collect();
        let slot = usize::try_from(a[0] % 8).unwrap_or(0);
        a[slot] = 0;
        let pick = usize::try_from(n % 8).unwrap_or(0);
        out.push(("bumpLocal", vec![n], a[7] * 100 + a[pick]));
    }
    for w in [0_i64, 5, -3, 1000] {
        out.push(("marks", vec![w], 7 * w));
    }
    for i in [0_i64, 7, 15] {
        out.push(("flags", vec![i], i + 1));
    }
    for n in [0_i64, 5, 999] {
        out.push(("once", vec![n], (n + 1) * 1000 + 2 * (n + 1) * 10));
    }
    for x in [0_i64, 4, -9, 1000] {
        out.push(("nested", vec![x], x * 100 + 7));
    }
    for x in [0_i64, 1, 99] {
        out.push(("narrow", vec![x], x * 32 + x));
    }
    out
}

#[test]
fn repeated_literals_match_on_every_backend() {
    let cases = cases();
    let report = run_all_backends("array_repeat", REPEAT_SAL, &cases);
    for ir in [&report.ir_o3, &report.ir_oz].into_iter().filter(|ir| !ir.is_empty()) {
        assert!(ir.contains("llvm.memset"), "`[0; 128]` must lower to one memset:\n{ir}");
        let zeros = ir.split("define").find(|d| d.contains("@\"zeros\"(")).unwrap_or_default();
        let stores = zeros.matches("store i64 0").count();
        assert!(stores < 8, "`[0; 128]` must not store slot by slot ({stores} zero stores):\n{zeros}");
    }
}

fn check_err(src: &str) -> String {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse {src}: {e}"));
    format!("{:?}", sal_core::check_module(&module).expect_err(src))
}

#[test]
fn repeated_literals_reject_owning_values_and_bad_counts() {
    for (src, needle) in [
        ("function f(s: String) returns Int\n  let xs = [s; 4]\n  return 0\nend\n", "cannot repeat `String`"),
        ("function f() returns Int effects [alloc]\n  let xs: Array<List<Int>, 2> = [listNew(); 2]\n  return 0\nend\n", "cannot repeat"),
        ("function f() returns Int\n  let xs: Array<Int, 4> = [0; 5]\n  return 0\nend\n", "expects 4"),
        ("function f() returns Int\n  let xs = [true; 3]\n  return arrayGet(xs, 0)\nend\n", "Int"),
    ] {
        let err = check_err(src);
        assert!(err.contains(needle), "{src}: {err}");
    }
    for (src, needle) in [
        ("function f() returns Int\n  let xs = [0; 0]\n  return 0\nend\n", "positive integer"),
        ("function f(n: Int) returns Int\n  let xs = [0; n]\n  return 0\nend\n", "positive integer count"),
        ("function f() returns Int\n  let xs = [0; 70000]\n  return 0\nend\n", "at most 65536"),
        ("function f() returns Int\n  let xs = [0, 1; 2]\n  return 0\nend\n", "`]`"),
        ("function f() returns Int\n  return (1; 2)\nend\n", "no semicolons"),
        ("function f() returns Int\n  return 1;\nend\n", "no semicolons"),
    ] {
        let err = sal_core::parse_module(src).expect_err(src);
        assert!(err.message.contains(needle), "{src}: {}", err.message);
    }
    let module = sal_core::parse_module("function f() returns Int\n  let xs = [[1; 2]; 3]\n  return 0\nend\n").expect("parse");
    let printed = sal_core::pretty_print_module(&module);
    assert!(printed.contains("[[1; 2]; 3]"), "{printed}");
    assert_eq!(sal_core::pretty_print_module(&sal_core::parse_module(&printed).expect("reparse")), printed, "round trip");
}

#[test]
fn array_set_copy_out_reads_are_sequenced_but_real_aliases_still_fail() {
    let ok = "record S\n  counts: Array<Int, 8>\nend\n\
function a(edit s: S, i: Int)\n  requires i >= 0 and i < 8\n  arraySet(edit s.counts, i, arrayGet(s.counts, i) + 1)\nend\n\
function b(edit xs: Array<Int, 8>)\n  arraySet(edit xs, arrayGet(xs, 0) % 8, arrayGet(xs, 1))\nend\n";
    let module = sal_core::parse_module(ok).expect("parse");
    sal_core::check_module(&module).expect("copy-out reads of the edited array are sequenced");
    for src in [
        // A nested `edit` of the same array inside the value is still a real alias.
        "function g(edit xs: Array<Int, 8>) returns Int\n  return 1\nend\n\
function f(edit xs: Array<Int, 8>)\n  arraySet(edit xs, 0, g(edit xs))\nend\n",
        // Handle-holding elements keep the conservative rule.
        "function f(edit xs: Array<String, 2>)\n  arraySet(edit xs, 0, arrayGet(xs, 1))\nend\n",
        // User calls keep full MVS exclusivity.
        "function g(edit xs: Array<Int, 8>, ys: Array<Int, 8>)\n  arraySet(edit xs, 0, arrayGet(ys, 0))\nend\n\
function f(edit xs: Array<Int, 8>)\n  g(edit xs, xs)\nend\n",
    ] {
        let err = check_err(src);
        assert!(err.contains("aliasing"), "{src}: {err}");
    }
}
