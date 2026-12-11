//! Phase 1.1.2 generics in SACE: contract surfaces carry type parameters, type parameters
//! are never symbol references, scoped validation accepts generic code, and rename keeps
//! type parameters and explicit call type arguments intact.

use sace_engine::LanguageAdapter;
use sace_model::Snapshot;
use sal_sace::SalAdapter;
use std::collections::BTreeSet;

const SRC: &str = "record Box<a>\n  v: a\nend\nchoice Tree<a>\n  Leaf(v: a)\n  Empty\nend\nrecord Plain\n  v: Int\nend\nfunction wrap<a>(x: a) returns Box<a>\n  return Box(v: x)\nend\nfunction first(t: Tree<b>, d: b) returns b\n  match t\n    case Leaf(v)\n      return v\n    case Empty\n      return d\n  end\nend\nfunction demo() returns Int32\n  let b = wrap<Int32>(5)\n  let t: Tree<Int32> = Leaf(v: b.v)\n  return first(t, 0)\nend\n";

fn import(src: &str) -> Snapshot {
    SalAdapter::new().parse_in_memory("generics.sal", src).unwrap_or_else(|e| panic!("import: {e:?}\n{src}"))
}

fn refs(snap: &Snapshot, id: &str) -> BTreeSet<String> {
    snap.symbols[id].refs.iter().map(|e| e.to.clone()).collect()
}

#[test]
fn contracts_carry_type_params_and_refs_skip_them() {
    let snap = import(SRC);
    let surface = |id: &str| snap.symbols[id].contract.surface.clone();
    assert_eq!(surface("sal:type:Box"), "record Box<a>(v:a)");
    assert_eq!(surface("sal:type:Tree"), "choice Tree<a>[Leaf(v:a)|Empty()]");
    // Non-generic declarations keep their Phase 1.1.1 surface (and contract hash).
    assert_eq!(surface("sal:type:Plain"), "record Plain(v:Int)");
    assert!(surface("sal:value:wrap").starts_with("function wrap<a>(x: a) returns Box<a>"), "{}", surface("sal:value:wrap"));
    // Gleam-style inference: `b` is a type parameter of `first` without an explicit list.
    assert!(surface("sal:value:first").starts_with("function first<b>(t: Tree<b>, d: b) returns b"), "{}", surface("sal:value:first"));
    assert_eq!(refs(&snap, "sal:value:wrap"), BTreeSet::from(["sal:type:Box".to_string()]));
    assert_eq!(refs(&snap, "sal:value:first"), BTreeSet::from(["sal:type:Tree".to_string()]));
    let demo = refs(&snap, "sal:value:demo");
    for id in ["sal:type:Tree", "sal:value:first", "sal:value:wrap"] {
        assert!(demo.contains(id), "{id} missing from {demo:?}");
    }
    assert!(snap.symbols.keys().all(|id| !id.ends_with(":a") && !id.ends_with(":b")));
    for symbol in snap.symbols.values() {
        assert!(symbol.refs.iter().all(|e| !e.to.ends_with(":a") && !e.to.ends_with(":b")), "{:?}", symbol.refs);
    }
}

#[test]
fn scoped_validation_accepts_generic_code_and_checks_type_args() {
    let adapter = SalAdapter::new();
    let snap = import(SRC);
    let all: BTreeSet<String> = snap.symbols.keys().cloned().collect();
    adapter.validate_scoped(&snap, &all).expect("generic module validates");
    adapter
        .validate_scoped(&snap, &BTreeSet::from(["sal:value:demo".to_string()]))
        .expect("demo validates with only its generic dependencies");
    let bad = import(&SRC.replace("wrap<Int32>(5)", "wrap<Missing>(5)"));
    let err = adapter
        .validate_scoped(&bad, &BTreeSet::from(["sal:value:demo".to_string()]))
        .expect_err("unknown call type argument is rejected");
    assert!(err.iter().any(|d| d.message.contains("Missing")), "{err:?}");
}

#[test]
fn contract_hashes_track_type_params_not_bodies() {
    let base = import(SRC);
    let hash = |snap: &Snapshot, id: &str| snap.symbols[id].contract.contract_hash.clone();
    let body_edit = import(&SRC.replace("  return Box(v: x)\n", "  let y = x\n  return Box(v: y)\n"));
    assert_eq!(hash(&base, "sal:value:wrap"), hash(&body_edit, "sal:value:wrap"));
    let renamed_param = import(&SRC.replace("record Box<a>\n  v: a\n", "record Box<t>\n  v: t\n"));
    assert_ne!(hash(&base, "sal:type:Box"), hash(&renamed_param, "sal:type:Box"));
}

#[test]
fn rename_keeps_type_params_and_rewrites_call_type_args() {
    let adapter = SalAdapter::new();
    let body = "function demo(x: Box<Int32>) returns Box<Int32>\n  return wrap<Box<Int32>>(x).v\nend\n";
    let renamed = adapter.rename_symbol_body("sal", body, "Box", "Crate", false).expect("rename type");
    assert_eq!(renamed, ("function demo(x: Crate<Int32>) returns Crate<Int32>\n  return wrap<Crate<Int32>>(x).v\nend\n".to_string(), 3));
    let renamed = adapter.rename_symbol_body("sal", body, "wrap", "pack", false).expect("rename fn");
    assert_eq!(renamed, ("function demo(x: Box<Int32>) returns Box<Int32>\n  return pack<Box<Int32>>(x).v\nend\n".to_string(), 1));
    let decl = adapter.rename_symbol_body("sal", "record Box<a>\n  v: a\nend\n", "Box", "Crate", true).expect("rename decl");
    assert_eq!(decl, ("record Crate<a>\n  v: a\nend\n".to_string(), 1));
    let generic_fn = "function wrap<a>(x: a) returns Box<a>\n  return Box(v: x)\nend\n";
    let (out, n) = adapter.rename_symbol_body("sal", generic_fn, "Box", "Crate", false).expect("rename in generic fn");
    assert_eq!((out.as_str(), n), ("function wrap<a>(x: a) returns Crate<a>\n  return Crate(v: x)\nend\n", 2));
    // A comparison is not a call with type arguments: `x < y > (z)` renames nothing of `y`.
    let cmp = "function f(x: Int, y: Int, z: Int) returns Bool\n  return x < y and y > (z)\nend\n";
    assert_eq!(adapter.rename_symbol_body("sal", cmp, "Box", "Crate", false).expect("rename").1, 0);
}

#[test]
fn p1_5_rename_handles_shift_closers_for_loops_and_spaced_comparisons() {
    let adapter = SalAdapter::new();
    let rename = |body: &str, old: &str, new: &str| adapter.rename_symbol_body("sal", body, old, new, false).expect("rename");
    // `>>` closes two type-argument lists; the type after it is still a reference.
    let nested = "function f(p: Pair<Option<Box<Int>>, OldType>) returns Pair<Option<Box<Int>>, OldType>\n  return p\nend\n";
    assert_eq!(rename(nested, "OldType", "NewType"), (nested.replace("OldType", "NewType"), 2));
    assert_eq!(rename(nested, "Box", "Crate").1, 2);
    // A `for ... end` block inside a `do` body does not end the function early.
    let looped = "function f() returns Int\n  effects none\ndo\n  for i in 0..3\n    let x = i\n  end\n  return 0\nend\nfunction g(x: OldType) returns OldType\n  return x\nend\n";
    assert_eq!(rename(looped, "OldType", "NewType"), (looped.replace("OldType", "NewType"), 2));
    // Spaced `<` / `>` are comparisons, never call type arguments.
    let spaced = "function f(foo: Int, bar: Int) returns Bool\n  return foo < bar > (false)\nend\n";
    for old in ["foo", "bar"] {
        assert_eq!(rename(spaced, old, "baz"), (spaced.to_string(), 0), "{old}");
    }
}
