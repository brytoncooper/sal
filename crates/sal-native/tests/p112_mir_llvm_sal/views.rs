//! Container and view programs for `p112_mir_llvm`: typed and legacy deterministic containers
//! (with their trapping getters) and zero-allocation `Slice` / `StrSlice` views.

/// Typed `Map` / `Set` / `Queue` probes (the rest live in [`CONTAINERS_MORE_SAL`]).
pub const CONTAINERS_SAL: &str = r#"record Pt
  x: Int
  y: Int
end
function typedMap(n: Int) returns Int effects [alloc]
  let m: Map<Int32, Float> = mapNew()
  for i in 0..n
    mapSet(m, i as Int32, (i as Float) * 2.0)
  end
  let removed = mapRemove(m, 1)
  var total = 0.0
  for i in 0..mapLength(m)
    total = total + mapValAt(m, i)
  end
  let r = if removed
    1
  else
    0
  end
  return (total as Int) * 100 + (mapKeyAt(m, 1) as Int) * 10 + r + (mapGet(m, 2) as Int) * 10000
end
function mapMiss(k: Int) returns Int effects [alloc]
  let m: Map<Int, Int> = mapNew()
  mapSet(m, 5, 50)
  return mapGet(m, k)
end
function mapAt(i: Int) returns Int effects [alloc]
  let m: Map<Int, Bool> = mapNew()
  mapSet(m, 9, true)
  let v = mapValAt(m, i)
  if v
    return mapKeyAt(m, i)
  end
  return -1
end
function typedSet(k: Int) returns Int effects [alloc]
  let s: Set<Int16> = setNew()
  setInsert(s, -3)
  setInsert(s, 7)
  setInsert(s, -3)
  let had = setRemove(s, 7)
  setInsert(s, 12)
  var score = setLength(s) as Int * 100 + setGetAt(s, 0) as Int
  if had and setContains(s, 12) and not setContains(s, 7)
    score = score + 10000
  end
  return score + setGetAt(s, k) as Int * 1000
end
function typedQueue(n: Int) returns Int effects [alloc]
  let q: Queue<Int8> = queueNew()
  for i in 0..n
    queuePush(q, (0 - i) as Int8)
  end
  let first = queuePeek(q)
  var total = 0
  while queueLength(q) > 0
    total = total + queuePop(q) as Int
  end
  return total * 10 + first as Int
end
"#;

/// The rest of the container probes: empty-container traps, typed `List` / `Pool`, and legacy
/// `Int`-handle containers.
pub const CONTAINERS_MORE_SAL: &str = r#"function emptyPop(k: Int) returns Int effects [alloc]
  let q = queueNew<Bool>()
  if k > 0
    queuePush(q, true)
  end
  let b = queuePop(q)
  if b
    return 1
  end
  return 0
end
function emptyPeek(k: Int) returns Int effects [alloc]
  let q: Queue<Int> = queueNew()
  if k > 0
    queuePush(q, k)
  end
  return queuePeek(q)
end
function typedList(i: Int) returns Int effects [alloc]
  let xs: List<Float32> = listNew()
  listPush(xs, 1.5)
  listPush(xs, -2.25)
  let names: List<String> = listNew()
  listPush(names, "hello")
  let v = listGet(xs, i) * 4.0
  return (v as Int) * 100 + stringLength(listGet(names, 0))
end
function typedPool(k: Int) returns Int effects [alloc]
  let p: Pool<UInt32> = poolNew()
  let a = poolAlloc(p, 4000000000)
  let b = poolAlloc(p, 7)
  poolSet(p, b, 9)
  let live = if poolIsLive(p, a)
    1
  else
    0
  end
  return (poolGet(p, a) / 1000000) as Int * 100 + poolGet(p, b) as Int * 10 + live + k
end
function legacy(k: Int) returns Int effects [alloc]
  let m = mapNew()
  mapSet(m, 3, 30)
  mapSet(m, 4, 40)
  let gone = mapRemove(m, 3)
  let s = setNew()
  setInsert(s, k)
  let q = queueNew()
  queuePush(q, 11)
  let l = listNew()
  listPush(l, 5)
  var score = mapKeyAt(m, 0) * 1000 + mapValAt(m, 0) + setGetAt(s, 0) * 100000 + queuePop(q) * 10000000 + listGet(l, 0) * 1000000000
  if gone
    score = score + 1
  end
  return score
end
function legacyTrap(k: Int) returns Int effects [alloc]
  let m = mapNew()
  mapSet(m, 3, 30)
  return mapKeyAt(m, k)
end
"#;

/// Array, list and record slices plus string views, with bounds traps.
pub const SLICES_SAL: &str = r#"record Pt
  x: Int
  y: Int
end
function sumSlice(s: Slice<Int>) returns Int
  var total = 0
  for i in 0..sliceLength(s)
    total = total + sliceGet(s, i)
  end
  return total
end
function arrSlice(a: Int, b: Int) returns Int
  let arr = [1, 2, 3, 4, 5]
  let s = asSlice(arr)
  let t = subSlice(s, a, b)
  return sumSlice(t) * 100 + sliceLength(t)
end
function nestedSlice(a: Int) returns Int
  let arr = [10, 20, 30, 40]
  let t = subSlice(subSlice(asSlice(arr), 1, 4), a, a + 1)
  return sliceGet(t, 0)
end
function sliceAt(i: Int) returns Int
  let arr: Array<Int32, 3> = [7, 8, 9]
  let s = asSlice(arr)
  return sliceGet(s, i as Int32) as Int
end
function listSlice(a: Int, b: Int) returns Int effects [alloc]
  let xs: List<Int32> = listNew()
  for i in 0..6
    listPush(xs, (i * i) as Int32)
  end
  let t = subSlice(asSlice(xs), a, b)
  var total = 0
  for i in 0..sliceLength(t)
    total = total + sliceGet(t, i) as Int
  end
  return total * 10 + sliceLength(t)
end
function listSliceAt(i: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 4)
  listPush(xs, 5)
  return sliceGet(subSlice(asSlice(xs), 1, 2), i)
end
function pointSlice(i: Int) returns Int
  let pts = [Pt(x: 1, y: 2), Pt(x: 3, y: 4), Pt(x: 5, y: 6)]
  let s = subSlice(asSlice(pts), 1, 3)
  let p = sliceGet(s, i)
  return p.x * 10 + p.y + sliceGet(s, 0).x * 1000
end
function strView(a: Int, b: Int) returns Int
  let text = "hello world"
  let v = asStrSlice(text)
  let w = strSubSlice(v, a, b)
  return strSliceLength(w) * 1000 + strSliceByteAt(w, 0)
end
function strSame(a: Int) returns Bool
  let text = "abcabc"
  let v = asStrSlice(text)
  return strSliceEquals(strSubSlice(v, 0, 3), strSubSlice(v, a, a + 3))
end
function strByte(i: Int) returns Int
  let text = "wxyz"
  let v = strSubSlice(asStrSlice(text), 1, 3)
  return strSliceByteAt(v, i)
end
function strLens(k: Int) returns Int
  let blank = ""
  let abc = "abc"
  let e = asStrSlice(blank)
  let f = strSubSlice(asStrSlice(abc), 3, 3)
  let same = if strSliceEquals(e, f)
    1
  else
    0
  end
  return strSliceLength(e) + strSliceLength(f) + same * 10 + k
end
"#;
