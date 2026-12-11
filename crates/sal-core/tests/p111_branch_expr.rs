//! Expression-valued `if` / `match` and the internal diverging `Never` type.

use sal_core::{Expr, Item, Stmt, check_module, parse_module, pretty_print_module};

fn check_ok(src: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    if let Err(e) = check_module(&module) {
        panic!("check failed: {:?}\n{src}", e.diagnostics);
    }
}

fn check_err(src: &str, needle: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    let Err(err) = check_module(&module) else {
        panic!("expected check error containing `{needle}`\n{src}");
    };
    assert!(
        err.diagnostics.iter().any(|d| d.message.contains(needle)),
        "expected `{needle}` in {:?}",
        err.diagnostics
    );
}

fn roundtrip(src: &str) -> String {
    let printed = pretty_print_module(&parse_module(src).expect("parse"));
    assert_eq!(pretty_print_module(&parse_module(&printed).expect("reparse")), printed);
    printed
}

const SIGN: &str = "function sign(x: Int) returns Int\n  let s = if x > 0\n    1\n  else if x < 0\n    -1\n  else\n    0\n  end\n  return s\nend\n";
const LIGHT: &str = "choice Light\n  Red\n  Amber\n  Green(seconds: Int)\nend\n";
const TICKET: &str = "must record Ticket\n  id: Int\nend\nextern function redeem(take ticket: Ticket) returns Int\n";

#[test]
fn if_expressions_parse_in_value_positions_and_roundtrip() {
    check_ok(SIGN);
    let module = parse_module(SIGN).expect("parse");
    let Item::Fn(f) = &module.items[0] else { panic!("function") };
    let Stmt::Let { value: Expr::If { else_body, .. }, .. } = &f.body[0] else { panic!("if expression") };
    assert!(matches!(else_body.as_slice(), [Stmt::Expr { expr: Expr::If { .. }, .. }]), "{else_body:?}");
    let printed = roundtrip(SIGN);
    assert!(printed.contains("  let s = if x > 0\n"), "{printed}");
    check_ok("function f(x: Int) returns Int\n  return if x > 3\n    x * 2\n  else\n    x\n  end\nend\n");
    check_ok("function f(x: Int) returns Int\n  var y = 0\n  y = if x > 3\n    let t = x * 2\n    t + 1\n  else\n    x\n  end\n  return y\nend\n");
    check_ok("function g(a: Int, b: Int) returns Int\n  return a + b\nend\nfunction f(x: Int) returns Int\n  return g(if x > 0\n    x\n  else\n    0\n  end, 1)\nend\n");
    check_ok("function f(x: Int8) returns Int8\n  let y: Int8 = if x > 0\n    1\n  else\n    2\n  end\n  return y\nend\n");
}

#[test]
fn match_expressions_bind_patterns_and_must_be_exhaustive() {
    let src = format!("{LIGHT}function wait(light: Light) returns Int\n  return match light\n    case Red\n      30\n    case Amber\n      5\n    case Green(seconds)\n      seconds\n  end\nend\n");
    check_ok(&src);
    let printed = roundtrip(&src);
    assert!(printed.contains("return match light"), "{printed}");
    check_ok("function f(x: Int) returns Bool\n  let small = match x\n    case 0\n      true\n    else\n      false\n  end\n  return small\nend\n");
    check_err(
        &format!("{LIGHT}function wait(light: Light) returns Int\n  return match light\n    case Red\n      30\n    case Amber\n      5\n  end\nend\n"),
        "non-exhaustive `match` on `Light`",
    );
}

#[test]
fn branch_expressions_reject_missing_else_mismatches_and_valueless_branches() {
    check_err("function f(x: Int) returns Int\n  let y = if x > 0\n    1\n  end\n  return y\nend\n", "`if` expression requires an `else` branch");
    check_err("function f(x: Int) returns Int\n  let y = if x > 0\n    1\n  else\n    true\n  end\n  return y\nend\n", "branches have mismatched types");
    check_err("function f(x: Int) returns Int\n  let y = if x > 0\n    let z = 1\n  else\n    2\n  end\n  return y\nend\n", "must end with a value");
    check_err("function f(x: Int) returns Int\n  let y = if x\n    1\n  else\n    2\n  end\n  return y\nend\n", "`if` condition must be `Bool`");
    // `Never` is internal: it cannot be written as a type.
    check_err("function f(x: Never) returns Int\n  return 0\nend\n", "unknown parameter type `Never`");
}

#[test]
fn diverging_branches_have_type_never() {
    check_ok("function f(x: Int) returns Int\n  let y = if x > 0\n    x\n  else\n    return 0\n  end\n  return y + 1\nend\n");
    // Every branch diverges: the statement ends the path, so no trailing return is required.
    check_ok("function f(x: Int) returns Int\n  let y: Int = if x > 0\n    return 1\n  else\n    return 2\n  end\nend\n");
    check_ok("function f(n: Int) returns Int\n  var total = 0\n  for i in 0..n\n    total = total + if i == 3\n      continue\n    else if i > 5\n      break\n    else\n      i\n    end\n  end\n  return total\nend\n");
    check_err("function f(x: Int) returns Int\n  let y = if x > 0\n    break\n  else\n    1\n  end\n  return y\nend\n", "`break` is only valid inside a `while` or `for` loop");
}

#[test]
fn branch_expressions_conserve_linear_must_values() {
    check_ok(&format!(
        "{TICKET}function f(x: Int) returns Int\n  let t = if x > 0\n    Ticket(id: x)\n  else\n    Ticket(id: 0)\n  end\n  return redeem(take t)\nend\n"
    ));
    check_err(
        &format!("{TICKET}function f(x: Int) returns Int\n  if x > 0\n    Ticket(id: x)\n  else\n    Ticket(id: 0)\n  end\n  return 0\nend\n"),
        "cannot be discarded",
    );
    check_err(
        &format!("{TICKET}function f(take t: Ticket, x: Int) returns Int\n  let n = if x > 0\n    redeem(take t)\n  else\n    0\n  end\n  return n\nend\n"),
        "consumed on only one branch of `if`",
    );
    check_err(
        &format!("{TICKET}function pair(take t: Ticket, n: Int) returns Int\n  return redeem(take t) + n\nend\nfunction f(take t: Ticket, x: Int) returns Int\n  return pair(take t, if x > 0\n    x\n  else\n    return 0\n  end)\nend\n"),
        "cannot combine `try` with linear `must` argument",
    );
    check_err(
        &format!("{TICKET}function f(x: Int) returns Int\n  for i in 0..3\n    let t = Ticket(id: i)\n    let n = if i == 1\n      break\n    else\n      redeem(take t)\n    end\n  end\n  return 0\nend\n"),
        "`break` cannot abandon unconsumed linear `must` value `t",
    );
}

#[test]
fn contract_branch_expressions_must_be_single_values() {
    check_ok("function f(x: Int) returns Int\n  requires (if x > 0\n    x\n  else\n    0 - x\n  end) >= 0\n  return x\nend\n");
    check_err("function f(x: Int) returns Int\n  requires if x > 0\n    let y = x\n    y > 0\n  else\n    true\n  end\n  return x\nend\n", "inside contracts must be a single value expression");
}
