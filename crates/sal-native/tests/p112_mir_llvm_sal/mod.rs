//! SAL programs for `p112_mir_llvm`: a generic `Option` / `Result` pipeline, a 10,000-node
//! `Own<Node>` list, `Own` edge paths, and structural `==` / `<` / `hash` probes (containers and views live in
//! [`views`], red-team regressions in [`redteam`]).

mod redteam;
mod views;

pub use redteam::{DEC_HASH_SAL, INFER_FIX_SAL, MONO_FIX_SAL, OWN_FIX_SAL, VIEW_FIX_SAL};
pub use views::{CONTAINERS_MORE_SAL, CONTAINERS_SAL, SLICES_SAL};

/// Generic records / functions, `try` over `Result` and `Option`, and the helpers.
pub const PIPELINE_SAL: &str = r#"choice AppError
  BadInput(code: Int)
  Overflow(limit: Int)
  Wrapped(stage: Int)
end
record Pair<a, b>
  first: a
  second: b
end
function swap<a, b>(p: Pair<a, b>) returns Pair<b, a>
  return Pair(first: p.second, second: p.first)
end
function boxed<a>(x: a) returns Own<a> effects [alloc]
  return own(x)
end
function parseDigit(x: Int) returns Result<Int, AppError>
  if x < 0 or x > 9
    return Err(BadInput(code: x))
  end
  return Ok(x)
end
function bounded(v: Int, limit: Int) returns Result<Int, AppError>
  if v > limit
    return Err(Overflow(limit: limit))
  end
  return Ok(v)
end
function combine(a: Int, b: Int) returns Result<Int, AppError>
  let x = try parseDigit(a)
  let y = try withContext(parseDigit(b), Wrapped(stage: 2))
  let z = try bounded(x * 10 + y, 50)
  return Ok(z)
end
function firstSome<a>(x: Option<a>, y: Option<a>) returns Option<a>
  if isSome(x)
    return x
  end
  return y
end
function errorCode(e: AppError) returns Int
  return match e
    case BadInput(code)
      100 + code
    case Overflow(limit)
      200 + limit
    case Wrapped(stage)
      300 + stage
  end
end
function pipeline(a: Int, b: Int) returns Int
  return match combine(a, b)
    case Ok(v)
      v
    case Err(e)
      0 - errorCode(e)
  end
end
function halve(x: Int) returns Option<Int>
  if x % 2 == 0
    return Some(x / 2)
  end
  return None
end
function quarter(x: Int) returns Option<Int>
  let h = try halve(x)
  let q = try halve(h)
  return Some(q)
end
function options(a: Int) returns Int
  let empty: Option<Int32> = None
  let picked = unwrapOr(firstSome(empty, Some(a as Int32)), -1) as Int
  let missing = match okOr(empty, BadInput(code: 7))
    case Ok(v)
      v as Int
    case Err(e)
      errorCode(e)
  end
  let p = swap(Pair(first: a, second: a > 3))
  let flag = if p.first
    1000
  else
    0
  end
  return picked + missing + flag + p.second + unwrapOr(quarter(a), -50)
end
function unboxedSum(a: Int) returns Int effects [alloc]
  let b = boxed(Pair(first: a, second: a * 2))
  let p = unbox(b)
  let ok = isOk(combine(a, 1)) and isErr(combine(a, 99)) and isNone(halve(a + 1))
  if ok
    return p.first + p.second
  end
  return p.first
end
"#;

/// An `Own<Node>` linked list: built with `take` moves, deep-cloned, summed, mutated, dropped.
pub const NODE_SAL: &str = r#"record Node
  value: Int
  next: Option<Own<Node>>
end
extern function sal_rt_live_allocations() returns Int
function build(n: Int) returns Option<Own<Node>> effects [alloc]
  var list: Option<Own<Node>> = None
  for i in 0..n
    list = Some(own(Node(value: i, next: take list)))
  end
  return list
end
function sumList(l: Option<Own<Node>>) returns Int
  return match l
    case Some(b)
      unbox(b).value + sumList(unbox(b).next)
    case None
      0
  end
end
function incAll(l: Option<Own<Node>>) returns Option<Own<Node>> effects [alloc]
  return match l
    case Some(b)
      Some(own(Node(value: unbox(b).value + 1, next: incAll(unbox(b).next))))
    case None
      None
  end
end
function bumpHead(take l: Option<Own<Node>>) returns Option<Own<Node>> effects [alloc]
  match l
    case Some(b)
      var node = unbox(b)
      node.value = node.value + 100
      return Some(own(take node))
    case None
      return None
  end
end
function scenario(n: Int) returns Int effects [alloc]
  let list = build(n)
  let copy = list
  let bumped = incAll(copy)
  let s1 = sumList(list)
  if sumList(bumped) - s1 != n
    return -1
  end
  let head = bumpHead(take bumped)
  return sumList(head) - s1 + sumList(copy) - s1
end
function ownLeaks(n: Int) returns Int effects [alloc]
  let r = scenario(n)
  return sal_rt_live_allocations() * 1000000 + r
end
function liveDuring(n: Int) returns Int effects [alloc]
  let list = build(n)
  let copy = list
  return sal_rt_live_allocations()
end
"#;

/// `Own` edge paths: scalar / nested / float boxes, box arrays, a recursive `Own<Tree>`, `edit`
/// fields, owning `while` conditions with `break` / `continue`, and owning branch joins.
pub const OWN_EDGE_SAL: &str = r#"record Cell
  label: Int
  inner: Own<Int32>
end
choice Tree
  Leaf(v: Int)
  Fork(l: Own<Tree>, r: Own<Tree>)
end
extern function sal_rt_live_allocations() returns Int
function tree(d: Int) returns Tree effects [alloc]
  if d == 0
    return Leaf(v: 1)
  end
  return Fork(l: own(tree(d - 1)), r: own(tree(d - 1)))
end
function leaves(t: Tree) returns Int
  return match t
    case Leaf(v)
      v
    case Fork(l, r)
      leaves(unbox(l)) + leaves(unbox(r))
  end
end
function bump(edit c: Cell, by: Int) effects [alloc]
  c.inner = own(unbox(c.inner) + by as Int32)
end
function scalars(k: Int) returns Int effects [alloc]
  let a = own(k as Int32)
  let b = own(own(k * 2))
  let f = own(2.5)
  var c = Cell(label: k, inner: own(5))
  bump(edit c, 10)
  let copy = c
  bump(edit c, 1)
  let inner = unbox(take b)
  return unbox(a) as Int + unbox(inner) + (unbox(f) * 2.0) as Int + unbox(c.inner) as Int * 100 + unbox(copy.inner) as Int * 10000
end
function arrays(i: Int) returns Int effects [alloc]
  var boxes = [own(1), own(2), own(3)]
  arraySet(edit boxes, i, own(40))
  let snapshot = boxes
  arraySet(edit boxes, 0, own(100))
  var total = 0
  for j in 0..3
    total = total + unbox(arrayGet(boxes, j)) * 1000 + unbox(arrayGet(snapshot, j))
  end
  return total
end
function flow(n: Int) returns Int effects [alloc]
  var acc = 0
  var i = 0
  while leaves(tree(0)) * i < n
    let held = own(i * 10)
    i = i + 1
    if i == 2
      continue
    end
    if i > 6
      break
    end
    acc = acc + unbox(held)
  end
  let pick = if n > 3
    own(n)
  else
    own(0 - n)
  end
  let m = match tree(2)
    case Leaf(v)
      v
    case Fork(l, r)
      leaves(unbox(l)) * 10
  end
  return acc * 1000 + unbox(pick) + m * 100000 + leaves(tree(3)) * 10000000
end
function edgeLeaks(k: Int) returns Int effects [alloc]
  let total = scalars(k) + arrays(1) + flow(k)
  if total == 0
    return -1
  end
  return sal_rt_live_allocations()
end
"#;

/// Structural equality, ordering and hashing over records, choices, text, decimals and boxes.
pub const STRUCTURAL_SAL: &str = r#"record P
  b: Int
  a: Int
end
choice Shape
  Dot
  Circle(r: Int)
  Square(s: Int32)
end
record Tag
  name: String
  price: Decimal
  flags: Array<Bool, 2>
  shape: Shape
end
record Link
  value: Int
  next: Option<Own<Link>>
end
function shape(k: Int, v: Int) returns Shape
  if k == 0
    return Dot
  end
  if k == 1
    return Circle(r: v)
  end
  return Square(s: v as Int32)
end
function hashP(a: Int, b: Int) returns UInt64
  return hash(P(b: b, a: a))
end
function hashShape(k: Int, v: Int) returns UInt64
  return hash(shape(k, v))
end
function hashTag(v: Int) returns UInt64
  let t = Tag(name: "x", price: 1.50 as Decimal, flags: [true, v > 0], shape: Circle(r: v))
  return hash(t)
end
function hashText(k: Int) returns UInt64
  if k == 0
    return hash("")
  end
  return hash("ab")
end
function hashWide(k: Int) returns UInt64
  let u: UInt64 = 18446744073709551615
  let small: Int8 = -2
  let opt: Option<Int> = None
  if k == 0
    return hash(u)
  end
  if k == 1
    return hash(small)
  end
  if k == 2
    return hash(opt)
  end
  return hash([k, 2, 3])
end
"#;

/// The rest of the structural probes: `Decimal` hashing / equality and record ordering.
pub const STRUCTURAL_MORE_SAL: &str = r#"function hashDec(k: Int) returns UInt64
  if k == 0
    return hash(1.0 as Decimal)
  end
  if k == 1
    return hash(1.00 as Decimal)
  end
  return hash(0.0 - 2.50 as Decimal)
end
function decEq() returns Bool
  let a = 1.0 as Decimal
  let b = 1.00 as Decimal
  return a == b and hash(a) == hash(b) and not (a < b) and a <= b
end
function cmpP(a1: Int, b1: Int, a2: Int, b2: Int) returns Int
  let x = P(b: b1, a: a1)
  let y = P(b: b2, a: a2)
  if x == y
    return 0
  end
  if x < y
    return -1
  end
  return 1
end
function cmpShape(k1: Int, v1: Int, k2: Int, v2: Int) returns Int
  let x = shape(k1, v1)
  let y = shape(k2, v2)
  if x == y
    return 0
  end
  if x < y
    return -1
  end
  return 1
end
function cmpText(k: Int) returns Int
  let ok = "ab" < "b" and "" < "a" and "abc" > "ab" and "ab" == "ab" and [1, 2] < [1, 3] and false < true
  if ok
    return 1
  end
  return 0
end
function links(n: Int) returns Option<Own<Link>> effects [alloc]
  var head: Option<Own<Link>> = None
  for i in 0..n
    head = Some(own(Link(value: i, next: take head)))
  end
  return head
end
function ownEq(n: Int) returns Int effects [alloc]
  let a = links(n)
  let b = a
  let c = links(n + 1)
  var score = 0
  if a == b and hash(a) == hash(b)
    score = score + 1
  end
  if a != c and a < c
    score = score + 10
  end
  return score
end
function hashLink(v: Int) returns UInt64 effects [alloc]
  return hash(Some(own(Link(value: v, next: None))))
end
"#;
