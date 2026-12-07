use sal_codegen::{EmitError, EmitTarget, emit_module};
use sal_core::ast::{
    CallArg, Expr, FnDecl, FnSig, Item, Module, Param, ParamMode, Span, Stmt, TypeExpr,
};
use sal_core::{check_module, parse_module};
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn find_swiftc() -> Option<PathBuf> {
    ["swiftc", "/home/admin/.local/bin/swiftc"].into_iter().find_map(|cand| {
        Command::new(cand).arg("--version").output().ok().filter(|o| o.status.success()).map(|_| PathBuf::from(cand))
    })
}

fn compile_and_run_swift(tag: &str, sal_src: &str, driver_swift: &str) -> Output {
    let swiftc = find_swiftc().expect("swiftc must be installed to execute Swift tests");
    let module = parse_module(sal_src).unwrap_or_else(|e| panic!("{tag} parse failed: {e}"));
    check_module(&module).unwrap_or_else(|e| panic!("{tag} check failed: {e}"));
    let emitted = emit_module(&module, EmitTarget::Swift).unwrap_or_else(|e| panic!("{tag} emit swift failed: {e}"));
    let full_src = format!("{emitted}\n// --- Driver ---\n{driver_swift}\n");
    let id = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal-w1-emit-sk-{}-{tag}-{id}", std::process::id()));
    fs::create_dir_all(&dir).expect("create swift temp dir");
    let src_path = dir.join("main.swift");
    let bin_path = dir.join("main_bin");
    fs::write(&src_path, &full_src).expect("write swift source");
    let compile = Command::new(&swiftc).args(["-O"]).arg(&src_path).arg("-o").arg(&bin_path).output().expect("spawn swiftc");
    if !compile.status.success() {
        let _ = fs::remove_dir_all(&dir);
        panic!("{tag}: swiftc failed:\n{full_src}\n--- STDERR ---\n{}", String::from_utf8_lossy(&compile.stderr));
    }
    let run = Command::new(&bin_path).output().expect("run swift binary");
    let _ = fs::remove_dir_all(&dir);
    run
}

fn assert_swift_ok(tag: &str, sal_src: &str, driver_swift: &str, expected: &str) {
    let out = compile_and_run_swift(tag, sal_src, driver_swift);
    assert!(
        out.status.success(),
        "{tag}: failed ({:?}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
}

fn run_swift_bin(tag: &str, sal_src: &str, driver_swift: &str, ok_case: (&str, &str), trap_cases: &[&str]) {
    let swiftc = find_swiftc().expect("swiftc must be installed to execute Swift tests");
    let module = parse_module(sal_src).unwrap_or_else(|e| panic!("{tag} parse failed: {e}"));
    check_module(&module).unwrap_or_else(|e| panic!("{tag} check failed: {e}"));
    let emitted = emit_module(&module, EmitTarget::Swift).unwrap_or_else(|e| panic!("{tag} emit swift failed: {e}"));
    let id = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal-w1-emit-sk-{}-{tag}-{id}", std::process::id()));
    fs::create_dir_all(&dir).expect("create swift temp dir");
    let (src_path, bin_path) = (dir.join("main.swift"), dir.join("main_bin"));
    fs::write(&src_path, format!("{emitted}\n{driver_swift}\n")).expect("write swift source");
    let comp = Command::new(&swiftc).args(["-O"]).arg(&src_path).arg("-o").arg(&bin_path).output().expect("spawn swiftc");
    assert!(comp.status.success(), "{tag}: swiftc failed:\n{emitted}\n{}", String::from_utf8_lossy(&comp.stderr));
    let ok = Command::new(&bin_path).arg(ok_case.0).output().expect("run swift ok");
    assert!(ok.status.success(), "{tag} `{}` failed: {}", ok_case.0, String::from_utf8_lossy(&ok.stderr));
    assert_eq!(String::from_utf8_lossy(&ok.stdout).trim(), ok_case.1, "{tag} stdout mismatch");
    for tc in trap_cases {
        let out = Command::new(&bin_path).arg(tc).output().expect("run swift trap");
        assert!(!out.status.success(), "{tag} `{tc}` should trap, got `{}`", String::from_utf8_lossy(&out.stdout));
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn swift_executes_match_nested_records_choices_and_edit_inout() {
    let sal = r#"
unit Score: Int
record Point
  x: Int
  y: Int
end
choice Shape
  Dot
  Rect(w: Int, h: Int)
  Shifted(origin: Point, pad: Int)
end
record Canvas
  origin: Point
  active: Shape
end
function areaOf(s: Shape) returns Int
  effects none
do
  match s
    case Dot
      return 1
    case Rect(w, h)
      return w * h
    case Shifted(pt, pad)
      return pt.x + pt.y + pad
  end
  return 0
end
function classify(n: Int, flag: Bool) returns Int
  effects none
do
  let mut bonus: Int = 0
  match flag
    case true
      bonus = 10
    case false
      bonus = 20
  end
  match n
    case 0
      return bonus
    case 1
      return bonus + 1
    else
      return bonus + n * 2
  end
end
function bumpScalar(edit v: Int, delta: Int) returns Unit
  effects none
do
  v = v + delta
end
function mutateNested(edit c: Canvas, dx: Int) returns Int
  effects none
do
  c.origin.x = c.origin.x + dx
  return areaOf(c.active) + c.origin.x
end
function valueSemanticsCheck() returns Int
  effects none
do
  let mut a = Canvas(origin: Point(x: 3, y: 4), active: Rect(w: 5, h: 6))
  let mut b = a
  b.origin.x = 99
  let r1 = mutateNested(edit a, 7)
  let mut counter: Int = 5
  bumpScalar(edit counter, 8)
  return r1 + a.origin.x + b.origin.x + counter
end
"#;
    let driver = r#"
let v1 = valueSemanticsCheck()
let v2 = classify(0, true) + classify(1, false) + classify(4, true)
let v3 = areaOf(Shape.Dot) + areaOf(Shape.Shifted(origin: Point(x: 2, y: 3), pad: 4))
print("\(v1),\(v2),\(v3)")
"#;
    assert_swift_ok("match_nested_edit", sal, driver, "162,49,10");
}

#[test]
fn swift_executes_bank_example_and_exact_decimal() {
    let bank_sal = include_str!("../../../examples/bank.sal");
    assert_swift_ok(
        "bank_example",
        bank_sal,
        r#"print("\(transferDemo(100, 35)),\(transferDemo(10, 50)),\(fibonacci(10))")"#,
        "35,-2,55",
    );
    let dec_sal = r#"
unit Money: Decimal
record Invoice
  subtotal: Money
  tax: Money
end
function decimalSuite() returns Int
  effects none
do
  let a: Decimal = 0.1
  let b: Decimal = 0.2
  let neg: Decimal = -0.3
  let sum: Decimal = a + b
  if not (sum == 0.3 and (sum + neg) == 0.0)
    return -10
  end
  let inv = Invoice(subtotal: (19.99 * 3) Money, tax: 0.03 Money)
  let total: Decimal = (inv.subtotal as Decimal) + (inv.tax as Decimal)
  let expected: Decimal = 60.00
  let s1 = decimalFromScaled(10, 1)
  let s2 = decimalFromScaled(100, 2)
  let s3 = decimalMul(decimalSub(decimalAdd(s1, decimalFromInt(2)), decimalFromScaled(5, 1)), decimalFromInt(4))
  if total == expected and decimalMantissa(total) == 60 and decimalScale(total) == 0 and decimalEquals(s1, s2) and decimalLessThan(s1, s3) and s3 == 10.0
    return (total as Int) + decimalMantissa(s3)
  end
  return -1
end
"#;
    assert_swift_ok("exact_decimal", dec_sal, "print(decimalSuite())", "70");
}

#[test]
fn swift_checked_overflow_divzero_narrowing_and_decimal_bounds_trap() {
    let trap_sal = r#"
function addI8(a: Int8, b: Int8) returns Int8
  effects none
do
  return a + b
end
function subU8(a: UInt8, b: UInt8) returns UInt8
  effects none
do
  return a - b
end
function divI64(a: Int, b: Int) returns Int
  effects none
do
  return a / b
end
function narrowToI8(x: Int) returns Int8
  effects none
do
  return x as Int8
end
function floatToI8(x: Float) returns Int8
  effects none
do
  return x as Int8
end
function decAdd(a: Decimal, b: Decimal) returns Decimal
  effects none
do
  return a + b
end
function decMul(a: Decimal, b: Decimal) returns Decimal
  effects none
do
  return a * b
end
"#;
    let driver = r#"
switch CommandLine.arguments[1] {
case "ok": print("\(addI8(100, 27)),\(narrowToI8(-128)),\(floatToI8(3.9)),\(floatToI8(-12.7))")
case "trap_i8_add": print(addI8(127, 1))
case "trap_u8_sub": print(subU8(0, 1))
case "trap_div_zero": print(divI64(10, 0))
case "trap_min_div_neg1": print(divI64(Int64.min, -1))
case "trap_narrow_i8": print(narrowToI8(200))
case "trap_float_nan": print(floatToI8(Double.nan))
case "trap_float_oor": print(floatToI8(200.0))
case "trap_dec_ov": print(decAdd(Decimal(string: "9999999999999999999999999999999999")!, Decimal(1)))
case "trap_dec_scale": print(decMul(Decimal(string: "0.0000000000000000000000000001")!, Decimal(string: "0.1")!))
default: fatalError("unknown case")
}
"#;
    run_swift_bin(
        "checked_traps",
        trap_sal,
        driver,
        ("ok", "127,-128,3,-12"),
        &[
            "trap_i8_add",
            "trap_u8_sub",
            "trap_div_zero",
            "trap_min_div_neg1",
            "trap_narrow_i8",
            "trap_float_nan",
            "trap_float_oor",
            "trap_dec_ov",
            "trap_dec_scale",
        ],
    );
}

#[test]
fn kotlin_emits_checked_executable_code_for_records_choices_match_and_decimal() {
    let sal = r#"
unit Money: Decimal
record Inner
  count: UInt8
end
record Envelope
  inner: Inner
  amount: Money
end
choice Action
  Noop
  Deposit(target: Inner, delta: Int)
end
function runCase(edit env: Envelope, act: Action, x: Int) returns Int
  effects none
do
  let mut total: Int = x + 1
  let copyEnv = env
  let narrowed: Int8 = x as Int8
  let mut i: Int = 0
  while i < 3
    total = total + (narrowed as Int)
    i = i + 1
  end
  if env.amount == 0.3 Money
    env.inner.count = env.inner.count + 1
  else if env.amount > 0.3 Money
    total = total - 1
  else
    total = total + 2
  end
  match act
    case Noop
      return total + (copyEnv.inner.count as Int)
    case Deposit(t, d)
      return total + (t.count as Int) + d
  end
end
function decimalCheck() returns Bool
  effects none
do
  let a: Decimal = 0.1
  let b: Decimal = 0.2
  return (a + b) == 0.3
end
function decToInt(d: Decimal) returns Int
  effects none
do
  return d as Int
end
"#;
    let module = parse_module(sal).expect("parse kotlin module");
    check_module(&module).expect("check kotlin module");
    let kt = emit_module(&module, EmitTarget::Kotlin).expect("emit kotlin");

    for needle in [
        "import java.math.BigDecimal",
        "typealias Money = BigDecimal",
        "data class Envelope(",
        "fun deepCopy(): Envelope = copy(inner = inner.deepCopy())",
        "sealed class Action {",
        "data object Noop : Action()",
        "data class Deposit(val target: Inner, val delta: Long) : Action()",
        "private fun salAddI64(a: Long, b: Long): Long = Math.addExact(a, b)",
        "private fun salAddU8(a: UByte, b: UByte): UByte",
        "private fun salDivI64(a: Long, b: Long): Long",
        "private fun salCheckDec(v: BigDecimal): BigDecimal",
        "val copyEnv: Envelope = (env).deepCopy()",
        "salCheckSigned((x).toLong(), -128L, 127L).toByte()",
        "salAddU8(env.inner.count, (1u).toUByte())",
        "when (__sal_m0) {",
        "is Action.Noop -> {",
        "is Action.Deposit -> {",
        "val t: Inner = __sal_m0.target.deepCopy()",
        "val d: Long = __sal_m0.delta",
        "((salDecAdd(a, b)).compareTo(salDecLit(\"0.3\")) == 0)",
        "salDecToSigned((d), Long.MIN_VALUE, 9223372036854775807L).toLong()",
    ] {
        assert!(kt.contains(needle), "Kotlin output missing `{needle}`:\n{kt}");
    }
    assert!(!kt.contains("-9223372036854775808L"), "Kotlin emitted out-of-range Long min:\n{kt}");

    let bank = parse_module(include_str!("../../../examples/bank.sal")).expect("parse bank");
    let bank_kt = emit_module(&bank, EmitTarget::Kotlin).expect("emit bank kotlin");
    assert!(bank_kt.contains("typealias Cents = Long"));
    assert!(bank_kt.contains("fun applyTransfer(from: Account, to: Account, amount: Long): Long"));
    assert!(bank_kt.contains("salSubI64(from.balance, amount)"));
    assert!(bank_kt.contains("salAddI64(to.balance, amount)"));
}

#[test]
fn swift_and_kotlin_fail_closed_on_unsupported_constructs() {
    let cases = [
        ("Pool", "record R\n  p: Pool<Int>\nend\n"),
        ("List", "record R\n  xs: List<Int>\nend\n"),
        ("Map", "record R\n  m: Map<Int, Int>\nend\n"),
        ("must record", "must record Ticket\n  id: Int\nend\n"),
        ("interface", "interface Clock\n  function now() returns Int\nend\n"),
        ("listNew", "function f() returns Int\n  effects [alloc]\ndo\n  let xs = listNew()\n  return listLength(xs)\nend\n"),
    ];
    for (needle, src) in cases {
        let m = parse_module(src).unwrap_or_else(|e| panic!("{needle}: {e}"));
        check_module(&m).unwrap_or_else(|e| panic!("{needle}: {e}"));
        for (target, tname) in [(EmitTarget::Swift, "swift"), (EmitTarget::Kotlin, "kotlin")] {
            let EmitError::Unsupported { target: t, construct } =
                emit_module(&m, target).expect_err("should fail closed");
            assert_eq!(t, tname);
            assert!(construct.contains(needle), "{t}: got `{construct}`");
        }
    }
    let span = Span::default();
    let wrap = |expr: Expr| Module {
        items: vec![Item::Fn(FnDecl {
            sig: FnSig {
                name: "f".to_string(),
                params: vec![Param { mode: ParamMode::Read, name: "x".to_string(), ty: TypeExpr::named("Int"), span }],
                ret: TypeExpr::named("Int"),
                effects: Default::default(),
                span,
            },
            contracts: Vec::new(),
            body: vec![Stmt::Return { value: Some(expr), span }],
        })],
    };
    let old_m = wrap(Expr::Old { expr: Box::new(Expr::Var("x".to_string(), span)), span });
    let try_m = wrap(Expr::Try { expr: Box::new(Expr::Var("x".to_string(), span)), span });
    for target in [EmitTarget::Swift, EmitTarget::Kotlin] {
        assert!(emit_module(&old_m, target).is_err());
        assert!(emit_module(&try_m, target).is_err());
    }
    let scalar_edit_kt = parse_module("function bump(edit x: Int) returns Int\n  effects none\ndo\n  x = x + 1\n  return x\nend\n").expect("parse");
    assert!(emit_module(&scalar_edit_kt, EmitTarget::Kotlin).is_err());
    let alias_arg = CallArg { mode: ParamMode::Edit, name: None, expr: Expr::Var("a".to_string(), span), span };
    let mut rec_alias = parse_module("record A\n  v: Int\nend\nfunction two(edit x: A, edit y: A) returns Int\n  effects none\ndo\n  return x.v + y.v\nend\n").expect("parse");
    rec_alias.items.push(Item::Fn(FnDecl {
        sig: FnSig { name: "bad".to_string(), params: Vec::new(), ret: TypeExpr::named("Int"), effects: Default::default(), span },
        contracts: Vec::new(),
        body: vec![
            Stmt::Let {
                mutable: true, name: "a".to_string(), ty: Some(TypeExpr::named("A")),
                value: Expr::Call { callee: "A".to_string(), args: vec![CallArg { mode: ParamMode::Read, name: Some("v".to_string()), expr: Expr::IntLit(1, span), span }], span },
                span,
            },
            Stmt::Return { value: Some(Expr::Call { callee: "two".to_string(), args: vec![alias_arg.clone(), alias_arg], span }), span },
        ],
    }));
    for target in [EmitTarget::Swift, EmitTarget::Kotlin] {
        assert!(emit_module(&rec_alias, target).is_err());
    }
}

#[test]
fn ast_fuzzer_regressions_swift_self_assign_div_guard_and_kotlin_edit_record() {
    let sal = "\
record Rec0\n  f0: Int\nend\n\
choice Ch0\n  C0V0\n  C0V1(p0: Int)\nend\n\
function reset(edit r: Rec0) returns Unit\n  effects none\ndo\n  r = r\n  r = Rec0(f0: 42)\nend\n\
function runGuarded() returns Int\n  effects none\ndo\n\
  let mut __sal_sa: Int = 1\n  let mut __sal_sa_0: Int = 2\n  __sal_sa = __sal_sa\n  __sal_sa_0 = __sal_sa_0\n\
  let mut r = Rec0(f0: 5)\n  reset(edit r)\n  r.f0 = r.f0\n\
  let mut x: Int = r.f0 + __sal_sa + __sal_sa_0\n  x = x\n  let d: Int = 0\n\
  if (d != 0 and d != -1) and ((-32 / d) >= 0)\n    x = x + 100\n  end\n\
  if (d != 0 and d != -1) and ((-32 % d) >= 0)\n    x = x + 200\n  end\n\
  match C0V1(p0: 7)\n    case C0V0\n      x = x + 300\n    case C0V1(v)\n      x = x + v\n  end\n\
  return x\nend\n\
function remI64(a: Int, b: Int) returns Int\n  effects none\ndo\n  return a % b\nend\n";
    let driver = "switch CommandLine.arguments[1] {\ncase \"ok\": print(runGuarded())\ncase \"rem_zero\": print(remI64(10, 0))\ncase \"rem_ov\": print(remI64(Int64.min, -1))\ndefault: fatalError()\n}\n";
    run_swift_bin("ast_reg", sal, driver, ("ok", "52"), &["rem_zero", "rem_ov"]);
    let m = parse_module(sal).expect("parse ast_reg");
    check_module(&m).expect("check ast_reg");
    let kt = emit_module(&m, EmitTarget::Kotlin).expect("emit ast_reg kotlin");
    assert!(kt.contains("fun assignFrom(src: Rec0)"), "Kotlin missing assignFrom:\n{kt}");
    assert!(kt.contains("r.assignFrom(Rec0(f0 = 42L))"), "Kotlin missing r.assignFrom:\n{kt}");
    assert!(!kt.contains("    r = Rec0("), "Kotlin must not reassign val edit param:\n{kt}");
}
