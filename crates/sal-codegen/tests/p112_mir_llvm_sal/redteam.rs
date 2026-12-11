//! Regression programs for the Phase 1.1.2 Wave 2A red-team findings: `old(...)` snapshots of
//! `Own` values, sibling early exits, borrowed snapshots across mutating siblings, fresh array
//! temporaries, record-field `Own` arrays and pool ids (`OWN_FIX_SAL`); mono hygiene and typing
//! (`MONO_FIX_SAL`, `INFER_FIX_SAL`); slice provenance and `subSlice` / detach ordering (`VIEW_FIX_SAL`); and
//! `Decimal` hash parity (`DEC_HASH_SAL`). Every leak probe returns `value * 1000 + live`.

/// P0-1, P0-2, P0-3, P0-5, P1-3 and P1-4.
pub const OWN_FIX_SAL: &str = r#"extern function sal_rt_live_allocations() returns Int
record Pair
  a: Own<Int>
  b: Int
end
record Holder
  items: Array<Own<Int>, 2>
  tag: Int
end
function makeOwn() returns Own<Int> effects [alloc]
  return own(1)
end
function replaceBox(edit x: Own<Int>) returns Int
  effects [alloc]
  ensures unbox(old(x)) == 1
  ensures unbox(old(makeOwn())) == 1
do
  x = own(2)
  return unbox(x)
end
function oldSnap(k: Int) returns Int effects [alloc]
  var b = own(1)
  let r = replaceBox(edit b)
  return r * 10 + unbox(b) + k
end
function oldSnapLeaks(k: Int) returns Int effects [alloc]
  let r = oldSnap(k)
  return r * 1000 + sal_rt_live_allocations()
end
function res(k: Int) returns Result<Int, Int>
  if k == 0
    return Err(9)
  end
  return Ok(k)
end
function pairTry(k: Int) returns Result<Int, Int> effects [alloc]
  let r = res(k)
  let p = Pair(a: own(1), b: try r)
  return Ok(unbox(p.a) + p.b)
end
function arrTry(k: Int) returns Result<Int, Int> effects [alloc]
  let r = res(k)
  let xs = [own(1), own(try r)]
  return Ok(unbox(arrayGet(xs, 0)) + unbox(arrayGet(xs, 1)))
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
function leakOnTry(k: Int) returns Int effects [alloc]
  let total = code(pairTry(k)) * 10000 + code(arrTry(k)) * 100 + code(consumeTry(k))
  return total * 1000 + sal_rt_live_allocations()
end
function overwriteFirst(edit xs: Array<Own<Int>, 2>) returns Int effects [alloc]
  arraySet(edit xs, 0, own(99))
  return 0
end
function uafArrayGet(k: Int) returns Int effects [alloc]
  var xs = [own(5), own(6)]
  let v = unbox(arrayGet(xs, overwriteFirst(edit xs)))
  let w = unbox(arrayGet(xs, overwriteFirst(edit xs) + 1))
  return v * 10000 + w * 100 + unbox(arrayGet(xs, 0)) - 99 + k
end
function uafLeaks(k: Int) returns Int effects [alloc]
  let r = uafArrayGet(k)
  return r * 1000 + sal_rt_live_allocations()
end
function lenFresh(k: Int) returns Int effects [alloc]
  return arrayLength([own(1), own(2)]) + k
end
function lenLeaks(k: Int) returns Int effects [alloc]
  let n = lenFresh(k)
  return n * 1000 + sal_rt_live_allocations()
end
function holderSet(k: Int) returns Int effects [alloc]
  var h = Holder(items: [own(1), own(2)], tag: k)
  arraySet(edit h.items, 0, own(9))
  arraySet(edit h.items, k, own(4))
  return unbox(arrayGet(h.items, 0)) * 10 + unbox(arrayGet(h.items, 1)) + h.tag * 100
end
function holderLeaks(k: Int) returns Int effects [alloc]
  let r = holderSet(k)
  return r * 1000 + sal_rt_live_allocations()
end
function idEq(k: Int) returns Int effects [alloc]
  let p: Pool<Int> = poolNew()
  let a = poolAlloc(p, k)
  let b = poolAlloc(p, k + 1)
  assertEq(a, a)
  assertEq(poolGet(p, a), k)
  let same = if k == 0
    a
  else
    b
  end
  assertEq(same, a)
  return poolGet(p, b) * 10 + poolGet(p, same)
end
"#;

/// P1-1 and P1-2.
pub const MONO_FIX_SAL: &str = r#"record __sal_opt_Int
  x: Int
end
function itemClash(k: Int) returns Int
  let u = __sal_opt_Int(x: k)
  let o: Option<Int> = Some(k + 1)
  return u.x * 100 + unwrapOr(o, 0)
end
function captureCrash(__sal_v1: String, opt: Option<Int>) returns Result<Int, String> effects [alloc]
  return okOr(opt, stringConcat(__sal_v1, "!"))
end
function capture(k: Int) returns Int effects [alloc]
  var opt: Option<Int> = None
  if k > 0
    opt = Some(k)
  end
  let __sal_v2 = 40
  let __sal_v3: Option<Int> = Some(2)
  return match captureCrash("ab", opt)
    case Ok(v)
      v + __sal_v2 + unwrapOr(__sal_v3, 0)
    case Err(e)
      0 - stringLength(e)
  end
end
function unwrapCompound(k: Int) returns Int
  var opt: Option<Int32> = None
  if k > 0
    opt = Some(k as Int32)
  end
  let x = unwrapOr(opt, 1 + 2)
  let y: Int32 = x * 2
  return y as Int
end
"#;

/// P1-5: an unannotated `Option` branch join and `c == Empty` on a user generic choice. The
/// `sal-core` checker still asks for annotations here, so this program is monomorphized from
/// the parsed module (the monomorphized output itself type-checks).
pub const INFER_FIX_SAL: &str = r#"choice Maybe<a>
  Empty
  Full(v: a)
end
function inferBranch(k: Int) returns Int
  let x = if k > 0
    Some(k)
  else
    None
  end
  let y = match k
    case 0
      Some(-7)
    case _
      None
  end
  return unwrapOr(x, -1) * 100 + unwrapOr(y, k * 2)
end
function genericEq(k: Int) returns Int
  var c: Maybe<Int> = Empty
  if k > 0
    c = Full(v: k)
  end
  if c == Empty
    return 1
  end
  if c != Empty and c == Full(v: k)
    return 2
  end
  return 3
end
"#;

/// P0-6 and P2-1.
pub const VIEW_FIX_SAL: &str = r#"extern function sal_rt_live_allocations() returns Int
record Cell2
  inner: Own<Int>
  tag: Int
end
function editThenSlice(edit arr: Array<Int, 4>) returns Int
  arraySet(edit arr, 0, 42)
  let s = asSlice(arr)
  return sliceGet(s, 0)
end
function sliceEdited(k: Int) returns Int
  var arr = [99, 1, 2, k]
  let r = editThenSlice(edit arr)
  return r * 100 + sliceGet(subSlice(asSlice(arr), 3, 4), 0)
end
function subRange(a: Int, b: Int) returns Int
  let arr = [10, 20, 30, 40, 50]
  let t = subSlice(asSlice(arr), a, b)
  return sliceLength(t)
end
function detach(k: Int) returns Int effects [alloc]
  let b = own(Cell2(inner: own(k), tag: 3))
  let c = unbox(take b)
  return unbox(c.inner) * 10 + c.tag
end
function detachLeaks(k: Int) returns Int effects [alloc]
  let r = detach(k)
  return r * 1000 + sal_rt_live_allocations()
end
"#;

/// P0-7: `hash` over `Decimal` values whose mantissa exceeds `Int` before normalization.
pub const DEC_HASH_SAL: &str = r#"extern function sal_rt_live_allocations() returns Int
function decHashBig(k: Int) returns Int
  let a = hash(1000000000000000000.0 as Decimal)
  let b = hash(1000000000000000000 as Decimal)
  let c = hash(1000000000000000000.000 as Decimal)
  if a == b and b == c
    return 1
  end
  return 0
end
function decHashWide(k: Int) returns UInt64
  if k == 0
    return hash(1.00000000000000000001 as Decimal)
  end
  if k == 1
    return hash(1000000000000000000.0 as Decimal)
  end
  return hash(-0.0 as Decimal)
end
function decHashZero(k: Int) returns Int
  if hash(-0.0 as Decimal) == hash(0.0 as Decimal) and hash(0.000 as Decimal) == hash(0 as Decimal)
    return 1
  end
  return 0
end
function decLeaks(k: Int) returns Int
  let r = decHashBig(k) + decHashZero(k)
  return r * 1000 + sal_rt_live_allocations()
end
"#;
