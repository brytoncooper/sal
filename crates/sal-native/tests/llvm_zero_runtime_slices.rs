//! Zero-runtime `Slice<T>` in LLVM: a module that never slices a `List` lowers `sliceGet` to a
//! direct array-backed read, so an exported `Slice<Int>` / `Slice<Record>` function (even one
//! that is not inlined) references neither `sal_rt_list_get` nor `sal_rt_take_arith_error` and
//! links without `libsal_rt.a`; a foreign list-backed view traps instead of reading garbage. A
//! module that does slice a `List` keeps the runtime fallback and still computes the same.

mod common;

use common::{TempDir, check_sal};
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_native::llvm::find_clang;
use sal_native::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object};
use std::fs;
use std::path::Path;
use std::process::Command;

const ARRAY_SLICES: &str = "record P\n  x: Int\n  y: Int\nend\n\
function sumSlice(s: Slice<Int>) returns Int\n  var t = 0\n  for i in 0..sliceLength(s)\n    t = t + sliceGet(s, i)\n  end\n  return t\nend\n\
function sumRecs(s: Slice<P>) returns Int\n  var t = 0\n  for i in 0..sliceLength(s)\n    let p = sliceGet(s, i)\n    t = t + p.x * p.y\n  end\n  return t\nend\n\
function pick(s: Slice<Int>, i: Int) returns Int\n  return sliceGet(s, i)\nend\n\
function driver(n: Int) returns Int\n  let xs = [1, 2, 3, n]\n  let ps = [P(x: 1, y: 2), P(x: n, y: 3)]\n\
  return sumSlice(asSlice(xs)) * 1000 + sumRecs(asSlice(ps)) + pick(subSlice(asSlice(xs), 1, 4), 2)\nend\n";

const LIST_SLICES: &str = "function sumSlice(s: Slice<Int>) returns Int\n  var t = 0\n  for i in 0..sliceLength(s)\n    t = t + sliceGet(s, i)\n  end\n  return t\nend\n\
function listDriver(n: Int) returns Int\n  effects [alloc]\ndo\n  let xs: List<Int> = listNew()\n  for i in 0..n\n    let _ = listPush(xs, i * i)\n  end\n\
  let arr = [5, 6, 7]\n  return sumSlice(asSlice(xs)) * 100 + sumSlice(subSlice(asSlice(xs), 1, n)) + sumSlice(asSlice(arr))\nend\n";

const C_VIEWS: &str = r#"#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
struct view { const void *base; int64_t len; int64_t list; };
struct p { int64_t x, y; };
extern int64_t sumSlice(const struct view *), sumRecs(const struct view *), pick(const struct view *, int64_t), driver(int64_t);
static void on_trap(int sig) { _Exit(128 + sig); }
int main(int argc, char **argv) {
  signal(SIGILL, on_trap); signal(SIGABRT, on_trap); signal(SIGTRAP, on_trap);
  static const int64_t xs[] = {4, 5, 6};
  static const struct p ps[] = {{2, 3}, {4, 5}};
  struct view v = {xs, 3, 0}, r = {ps, 2, 0}, listed = {xs, 3, 7};
  switch (argc > 1 ? atoi(argv[1]) : 0) {
    case 0: printf("%lld %lld %lld %lld\n", (long long)sumSlice(&v), (long long)sumRecs(&r), (long long)pick(&v, 2), (long long)driver(10)); return 0;
    case 1: return (int)pick(&listed, 0);
    case 2: return (int)pick(&v, 3);
  }
  return 99;
}
"#;

fn undefined_symbols(obj: &Path) -> Option<String> {
    let out = Command::new("nm").arg("-u").arg(obj).output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).into_owned())
}

#[test]
fn array_only_slices_link_without_the_runtime() {
    if find_clang().is_none() {
        eprintln!("skipping: no clang");
        return;
    }
    let module = check_sal(ARRAY_SLICES);
    let dir = TempDir::new("zero_rt_slices");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        for entries in [vec!["sumSlice", "sumRecs", "pick", "driver"], vec!["pick", "sumRecs"]] {
            let options = LlvmBuildOptions { opt, entries: Some(entries.iter().map(|e| (*e).to_string()).collect()), ..LlvmBuildOptions::default() };
            let art = compile_module_llvm_object(&module, &options).unwrap_or_else(|e| panic!("{opt:?}: {e}"));
            for sym in ["sal_rt_list_get", "sal_rt_take_arith_error", "sal_rt_"] {
                assert!(!art.ir.contains(sym), "{opt:?} {entries:?}: `{sym}` referenced:\n{}", art.ir);
            }
            assert!(!art.needs_sal_runtime(), "{opt:?} {entries:?}: object needs libsal_rt.a");
            let obj = dir.path().join(format!("{opt:?}_{}.o", entries.len()));
            fs::write(&obj, &art.object_bytes).expect("write object");
            if let Some(undef) = undefined_symbols(&obj) {
                assert!(!undef.contains("sal_rt_"), "{opt:?} {entries:?}: nm -u lists runtime symbols:\n{undef}");
            }
            if entries.len() < 4 {
                continue;
            }
            let exe = dir.path().join(format!("{opt:?}"));
            link_c_harness_with_libs(&obj, &[], &[], C_VIEWS, &exe).unwrap_or_else(|e| panic!("{opt:?}: standalone link: {e}"));
            let run = |k: &str| Command::new(&exe).arg(k).output().expect("run harness");
            let ok = run("0");
            assert!(ok.status.success(), "{opt:?}: {}", String::from_utf8_lossy(&ok.stderr));
            assert_eq!(String::from_utf8_lossy(&ok.stdout).trim(), "15 26 6 16042", "{opt:?}");
            for k in ["1", "2"] {
                let trap = run(k);
                assert!(trap.status.code().is_none_or(|c| c >= 128), "{opt:?} case {k}: a list-backed / out-of-range view must trap, got {:?}", trap.status);
            }
        }
    }
}

#[test]
fn list_backed_slices_keep_the_runtime_fallback() {
    if find_clang().is_none() {
        eprintln!("skipping: no clang");
        return;
    }
    let module = check_sal(LIST_SLICES);
    let dir = TempDir::new("list_slices");
    let archive = dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).expect("build libsal_rt.a");
    let c_main = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t listDriver(int64_t);\nint main(void) {\n  printf(\"%lld %lld\\n\", (long long)listDriver(6), (long long)listDriver(1));\n  return 0;\n}\n";
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, entries: Some(vec!["listDriver".into(), "sumSlice".into()]), ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&module, &options).unwrap_or_else(|e| panic!("{opt:?}: {e}"));
        assert!(art.ir.contains("sal_rt_list_get"), "{opt:?}: a sliced List must keep the runtime read:\n{}", art.ir);
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        fs::write(&obj, &art.object_bytes).expect("write object");
        link_c_harness_with_libs(&obj, &[archive.as_path()], &flags, c_main, &exe).unwrap_or_else(|e| panic!("{opt:?}: link: {e}"));
        let out = Command::new(&exe).output().expect("run");
        assert!(out.status.success(), "{opt:?}: {}", String::from_utf8_lossy(&out.stderr));
        // n = 6: squares 0..36 sum to 55; subSlice 1..6 sums 55; the array adds 18.
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), format!("{} {}", 55 * 100 + 55 + 18, 18), "{opt:?}");
    }
}
