//! W5: zero-copy nested `arrayGet` / field-of-`arrayGet` reads agree on every backend.
//!
//! Nested reads (`arrayGet(arrayGet(a, i), j)`, 3-D arrays, `arrayGet(recs, i).field`,
//! records holding 2-D arrays, element arguments to read-only helpers) index their backing
//! storage in place, and `arrayGet(a, idx)` skips its array snapshot when `idx` provably
//! cannot write `a` (self-indexing `arrayGet(a, arrayGet(b, i))`, an index that edits another
//! local). An index that *does* edit the array (directly or through a closure's `edit`
//! capture) still reads the value from before the edit, and mutation after a read is seen by
//! later reads only. Every case runs on the JIT, LLVM `-O3` / `-Oz`, AOT, WASM and Lean.

mod backend_parity;

use backend_parity::{Case, run_all_backends};

const NESTED_SAL: &str = "\
record P\n  x: Int\n  y: Int\n  tag: Array<Int, 4>\nend\n\
record Grid\n  cells: Array<Array<Int, 8>, 6>\n  n: Int\nend\n\
function grid(k: Int) returns Array<Array<Int, 8>, 6>\n  var g = [[0; 8]; 6]\n  for r in 0..6\n    var row = [0; 8]\n    for c in 0..8\n      arraySet(edit row, c, k * 100 + r * 10 + c)\n    end\n    arraySet(edit g, r, row)\n  end\n  return g\nend\n\
function recs(k: Int) returns Array<P, 4>\n  var ps = [P(x: 0, y: 0, tag: [0; 4]); 4]\n  for i in 0..4\n    arraySet(edit ps, i, P(x: k + i, y: k * i, tag: [i, i + 1, i + 2, k]))\n  end\n  return ps\nend\n\
function sumP(p: P) returns Int\n  return p.x + p.y + arrayGet(p.tag, 3)\nend\n\
function rowSum(r: Array<Int, 8>) returns Int\n  return arrayGet(r, 0) + arrayGet(r, 7)\nend\n\
function get2(k: Int, i: Int, j: Int) returns Int\n  let g = grid(k)\n  return arrayGet(arrayGet(g, i), j)\nend\n\
function get3(k: Int, i: Int, j: Int) returns Int\n  let cube = [grid(k), grid(k + 1)]\n  return arrayGet(arrayGet(arrayGet(cube, i), j), (j + 3) % 8)\nend\n\
function fieldOf(k: Int, i: Int) returns Int\n  let ps = recs(k)\n  return arrayGet(ps, i).y * 1000 + arrayGet(arrayGet(ps, i).tag, 2)\nend\n\
function passElem(k: Int, i: Int) returns Int\n  let ps = recs(k)\n  return sumP(arrayGet(ps, i))\nend\n\
function inRecord(k: Int, i: Int, j: Int) returns Int\n  let gr = Grid(cells: grid(k), n: k)\n  return arrayGet(arrayGet(gr.cells, i), j) + rowSum(arrayGet(gr.cells, i)) + gr.n\nend\n\
function selfIdx(k: Int, i: Int) returns Int\n  let a = [7, 6, 5, 4, 3, 2, 1, 0]\n  let b = [k % 8, 1, 2, 3, 4, 5, 6, 7]\n  return arrayGet(a, arrayGet(b, i)) * 10 + arrayGet(a, arrayGet(a, arrayGet(b, i)))\nend\n\
function bump(edit c: Int) returns Int\n  c = c + 1\n  return c\nend\n\
function sideIdx(k: Int, i: Int) returns Int\n  let g = grid(k)\n  var c = i\n  let v = arrayGet(arrayGet(g, bump(edit c)), bump(edit c))\n  return v * 100 + c\nend\n\
function poke(edit xs: Array<Int, 8>, i: Int) returns Int\n  arraySet(edit xs, i, 999)\n  return i\nend\n\
function editInIndex(k: Int, i: Int) returns Int\n  var xs = [k, k + 1, k + 2, k + 3, k + 4, k + 5, k + 6, k + 7]\n  let before = arrayGet(xs, poke(edit xs, i))\n  return before * 1000 + arrayGet(xs, i)\nend\n\
function closureEdit(k: Int, i: Int) returns Int\n  var xs = [k, k + 1, k + 2, k + 3, k + 4, k + 5, k + 6, k + 7]\n  let f = function() returns Int do\n    arraySet(edit xs, i, 555)\n    return i\n  end\n  let before = arrayGet(xs, f())\n  return before * 1000 + arrayGet(xs, i)\nend\n\
function mutateAfter(k: Int, i: Int, j: Int) returns Int\n  var g = grid(k)\n  let before = arrayGet(arrayGet(g, i), j)\n  var row = arrayGet(g, i)\n  arraySet(edit row, j, 42)\n  arraySet(edit g, i, row)\n  return before * 1000 + arrayGet(arrayGet(g, i), j)\nend\n";

fn cases() -> Vec<Case> {
    let cell = |k: i64, r: i64, c: i64| k * 100 + r * 10 + c;
    let mut out: Vec<Case> = Vec::new();
    for (k, i, j) in [(1_i64, 0_i64, 0_i64), (2, 5, 7), (3, 2, 4)] {
        out.push(("get2", vec![k, i, j], cell(k, i, j)));
        out.push(("inRecord", vec![k, i, j], cell(k, i, j) + cell(k, i, 0) + cell(k, i, 7) + k));
        out.push(("mutateAfter", vec![k, i, j], cell(k, i, j) * 1000 + 42));
    }
    for (k, i, j) in [(1_i64, 0_i64, 0_i64), (4, 1, 5), (2, 1, 3)] {
        out.push(("get3", vec![k, i, j], cell(k + i, j, (j + 3) % 8)));
    }
    for (k, i) in [(3_i64, 0_i64), (5, 3), (-2, 2)] {
        out.push(("fieldOf", vec![k, i], k * i * 1000 + i + 2));
        out.push(("passElem", vec![k, i], (k + i) + k * i + k));
        out.push(("editInIndex", vec![k, i], (k + i) * 1000 + 999));
        out.push(("closureEdit", vec![k, i], (k + i) * 1000 + 555));
    }
    let a = [7_i64, 6, 5, 4, 3, 2, 1, 0];
    for (k, i) in [(0_i64, 0_i64), (3, 0), (5, 4), (9, 7)] {
        let bi = if i == 0 { k % 8 } else { i };
        let first = a[usize::try_from(bi).unwrap_or(0)];
        out.push(("selfIdx", vec![k, i], first * 10 + a[usize::try_from(first).unwrap_or(0)]));
    }
    for (k, i) in [(1_i64, 0_i64), (2, 3), (3, 4)] {
        out.push(("sideIdx", vec![k, i], cell(k, i + 1, i + 2) * 100 + i + 2));
    }
    out
}

#[test]
fn zero_copy_nested_reads_match_on_every_backend() {
    let _ = run_all_backends("zerocopy_index", NESTED_SAL, &cases());
}
