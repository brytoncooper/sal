//! Phase 1.1.2 Wave 2B red-team regressions for the Cranelift JIT `Own<T>` discipline: `take`
//! of a temporary's field (P0-1), `old(...)` snapshots of mutated boxes (P0-2), sibling early
//! exits through `try` (P0-3), branch tails bound inside the branch (P0-4), fail-closed map /
//! set keys (P0-5) and unboxable payloads (P0-6), `ensures` over `result` and `take` parameters
//! (P1-1), structural `assertEq` on boxes and views (P1-5) and untyped container traps (P1-7).
//! Every successful call must leave zero live runtime allocations.

mod common;

use common::{check_sal, lock_and_reset};
use sal_codegen::jit::compile_module_native;
use sal_codegen::runtime::sal_rt_live_allocations;

/// `take` of temporaries (P0-1), `old` snapshots (P0-2), `try` sibling exits (P0-3) and
/// `ensures` over `result` and a returned `take` parameter (P1-1).
const OWN_SAL: &str = r#"record Inner
  v: Own<Int>
end
record Outer
  a: Inner
  b: Int
end
record Pair
  a: Own<Int>
  b: Int
end
choice Two
  L(x: Own<Int>)
  R(z: Own<Int>)
end
function makeOuter(k: Int) returns Outer effects [alloc]
  return Outer(a: Inner(v: own(k)), b: 1)
end
function keep(take x: Inner) returns Inner
  return x
end
function takeTemp(k: Int) returns Int effects [alloc]
  var held = Inner(v: own(0))
  if k > 0
    held = keep(take makeOuter(k).a)
  end
  return unbox(held.v)
end
function replaceBox(edit x: Own<Int>) returns Int
  effects [alloc]
  ensures unbox(old(x)) == 1
do
  x = own(2)
  return unbox(x)
end
function oldSnap(k: Int) returns Int effects [alloc]
  var b = own(1)
  let r = replaceBox(edit b)
  return r * 10 + unbox(b) + k
end
function res(k: Int) returns Result<Int, Int>
  if k == 0
    return Err(9)
  end
  return Ok(k)
end
function okPair(k: Int) returns Result<Pair, Int> effects [alloc]
  let r = res(k)
  return Ok(Pair(a: own(1), b: try r))
end
function pairTry(k: Int) returns Result<Int, Int> effects [alloc]
  let r = res(k)
  let p = Pair(a: own(1), b: try r)
  return Ok(unbox(p.a) + p.b)
end
function consume(take x: Own<Int>, y: Int) returns Int effects [alloc]
  return unbox(x) + y
end
function consumeTry(k: Int) returns Result<Int, Int> effects [alloc]
  let r = res(k)
  let x = own(5)
  return Ok(consume(take x, try r))
end
function code(r: Result<Int, Int>) returns Int
  return match r
    case Ok(v)
      v
    case Err(e)
      0 - e
  end
end
function pairCode(r: Result<Pair, Int>) returns Int
  return match r
    case Ok(p)
      unbox(p.a) + p.b
    case Err(e)
      0 - e
  end
end
function tryAll(k: Int) returns Int effects [alloc]
  return pairCode(okPair(k)) * 10000 + code(pairTry(k)) * 100 + code(consumeTry(k))
end
function giveBack(take x: Own<Int>) returns Own<Int>
  effects [alloc]
  ensures unbox(result) == unbox(x)
do
  return x
end
function ensuresTake(k: Int) returns Int effects [alloc]
  let o = own(k)
  let b = giveBack(take o)
  return unbox(b)
end
"#;

/// Branch tails (P0-4), `assertEq` (P1-5) and untyped containers (P1-7).
const TAIL_SAL: &str = r#"function ifOwn(k: Int) returns Int effects [alloc]
  let a = 5
  let x = if k > 0
    let a = own(10)
    a
  else
    let b = own(20)
    b
  end
  return unbox(x) + a
end
function pick(t: Two) returns Int effects [alloc]
  let y = match t
    case L(x)
      x
    case R(z)
      z
  end
  return unbox(y)
end
function matchOwn(k: Int) returns Int effects [alloc]
  return pick(L(x: own(k))) * 100 + pick(R(z: own(k + 1)))
end
function eqOwn(k: Int) returns Int effects [alloc]
  assertEq(own(k), own(k))
  assertEq(Pair(a: own(k), b: 2), Pair(a: own(k), b: 2))
  let a = own(own(k))
  let b = own(own(k))
  assertEq(a, b)
  return k
end
function eqOwnFail(k: Int) returns Int effects [alloc]
  assertEq(own(k), own(k + 1))
  return k
end
function eqStr(k: Int) returns Int
  let a = "abc"
  let b = "xabc"
  assertEq(asStrSlice(a), strSubSlice(asStrSlice(b), 1, 4))
  return k
end
function eqStrFail(k: Int) returns Int
  let a = "abc"
  let b = "abd"
  assertEq(asStrSlice(a), asStrSlice(b))
  return k
end
function untypedSet(k: Int) returns Int effects [alloc]
  let s = setNew()
  return setGetAt(s, k)
end
"#;

/// `OWN_SAL` followed by `TAIL_SAL`.
fn full() -> String {
    [OWN_SAL, TAIL_SAL].concat()
}

/// Compiles `src`, runs `name(arg)` and checks the result and that nothing stayed allocated.
fn run_clean(src: &str, name: &str, arg: i64, want: i64) {
    let _guard = lock_and_reset();
    let compiled = compile_module_native(&check_sal(src)).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    assert_eq!(compiled.call_i64(name, &[arg]).ok(), Some(want), "{name}({arg})");
    assert_eq!(sal_rt_live_allocations(), 0, "{name}({arg}) leaked runtime allocations");
}

/// Runs `name(arg)` and expects a runtime trap.
fn run_trap(src: &str, name: &str, arg: i64) {
    let _guard = lock_and_reset();
    let compiled = compile_module_native(&check_sal(src)).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    let got = compiled.call_i64(name, &[arg]);
    assert!(got.is_err(), "{name}({arg}) must trap, got {got:?}");
}

/// Expects the JIT to reject `src` with an error mentioning `needle`.
fn rejects(src: &str, needle: &str) {
    let _guard = lock_and_reset();
    match compile_module_native(&check_sal(src)) {
        Ok(_) => panic!("JIT must reject:\n{src}"),
        Err(e) => assert!(e.to_string().contains(needle), "error `{e}` lacks `{needle}`"),
    }
}

#[test]
fn p0_1_take_of_temporary_field_deep_clones() {
    run_clean(OWN_SAL, "takeTemp", 7, 7);
    run_clean(OWN_SAL, "takeTemp", 0, 0);
}

#[test]
fn p0_2_old_snapshot_survives_mutation() {
    run_clean(OWN_SAL, "oldSnap", 3, 25);
}

#[test]
fn p0_3_try_sibling_exit_drops_partial_values() {
    run_clean(OWN_SAL, "tryAll", 0, -90_909);
    run_clean(OWN_SAL, "tryAll", 2, 30_307);
}

#[test]
fn p0_4_branch_tail_types_see_body_bindings() {
    run_clean(&full(), "ifOwn", 1, 15);
    run_clean(&full(), "ifOwn", 0, 25);
    run_clean(&full(), "matchOwn", 4, 405);
}

#[test]
fn p0_5_map_and_set_keys_fail_closed() {
    rejects("function strMap() returns Int effects [alloc]\n  let m = mapNew<String, Int>()\n  mapSet(m, \"a\", 1)\n  let n = mapLength(m)\n  mapDrop(m)\n  return n\nend\n", "key");
    rejects("function strSet() returns Int effects [alloc]\n  let s = setNew<String>()\n  setInsert(s, \"a\")\n  let n = setLength(s)\n  setDrop(s)\n  return n\nend\n", "key");
}

#[test]
fn p0_6_unboxable_payloads_fail_closed() {
    rejects("record WithList\n  xs: List<Int>\nend\nfunction boxList() returns Int effects [alloc]\n  let o = own(WithList(xs: listNew<Int>()))\n  return 0\nend\n", "cannot be boxed");
    rejects("record WithDec\n  d: Decimal\nend\nrecord Wrap\n  w: WithDec\nend\nfunction boxDec() returns Int effects [alloc]\n  let o = own(own(Wrap(w: WithDec(d: decimalFromInt(1)))))\n  return 0\nend\n", "cannot be boxed");
}

#[test]
fn p1_1_ensures_sees_result_and_take_params() {
    run_clean(OWN_SAL, "ensuresTake", 4, 4);
}

#[test]
fn p1_5_assert_eq_compares_boxes_and_views_structurally() {
    run_clean(&full(), "eqOwn", 6, 6);
    run_clean(&full(), "eqStr", 1, 1);
    run_trap(&full(), "eqOwnFail", 1);
    run_trap(&full(), "eqStrFail", 1);
}

#[test]
fn p1_7_untyped_container_reads_trap() {
    run_trap(&full(), "untypedSet", 5);
}
