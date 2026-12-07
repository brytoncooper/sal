use sal_core::{check_module, parse_module};

#[test]
fn returning_live_must_variable_transfers_ownership_without_false_move_error() {
    let ok_src = r#"
must record Ticket
  id: Int
end

function makeTicket(id: Int) returns Ticket
do
  let t = Ticket(id: id)
  return t
end
"#;
    let m = parse_module(ok_src).expect("parse");
    check_module(&m).expect("returning live `must` variable should transfer ownership cleanly");
}

#[test]
fn returning_already_moved_must_variable_is_still_rejected() {
    let bad_src = r#"
must record Ticket
  id: Int
end

function consumeTicket(take ticket: Ticket) returns Int
do
  return 0
end

function badReturnMoved() returns Ticket
do
  let t = Ticket(id: 1)
  let _ = consumeTicket(take t)
  return t
end
"#;
    let m = parse_module(bad_src).expect("parse");
    let err = check_module(&m).expect_err("must reject returning an already-moved `must` variable");
    assert!(
        err.diagnostics
            .iter()
            .any(|d| d.message.contains("use of moved value `t`")),
        "unexpected diags: {:?}",
        err.diagnostics
    );
}

#[test]
fn rejects_take_and_read_on_same_root_in_either_order() {
    let take_then_read = r#"
record Boxed
  value: Int
end

function useBoth(take a: Boxed, b: Boxed) returns Int
do
  return b.value
end

function badOrder() returns Int
do
  let b = Boxed(value: 7)
  return useBoth(take b, b)
end
"#;
    let err1 = check_module(&parse_module(take_then_read).expect("parse"))
        .expect_err("must reject `take b` followed by `read b` in same call");
    assert!(
        err1.diagnostics
            .iter()
            .any(|d| d.message.contains("MVS aliasing violation")),
        "unexpected diags: {:?}",
        err1.diagnostics
    );

    let read_then_take = r#"
record Boxed
  value: Int
end

function useBoth(a: Boxed, take b: Boxed) returns Int
do
  return a.value
end

function badOrderRev() returns Int
do
  let b = Boxed(value: 7)
  return useBoth(b, take b)
end
"#;
    let err2 = check_module(&parse_module(read_then_take).expect("parse"))
        .expect_err("must reject `read b` followed by `take b` in same call");
    assert!(
        err2.diagnostics
            .iter()
            .any(|d| d.message.contains("MVS aliasing violation")),
        "unexpected diags: {:?}",
        err2.diagnostics
    );
}

#[test]
fn rejects_copying_or_reading_linear_must_binding_and_allows_valid_transfers() {
    let dup_src = r#"
must record Ticket
  id: Int
end
extern function finish(take ticket: Ticket) returns Int
function dup() returns Int
do
  let t = Ticket(id: 1)
  let copy = t
  let first = finish(take t)
  return finish(take copy)
end
"#;
    let err = check_module(&parse_module(dup_src).expect("parse"))
        .expect_err("must reject copying linear `must` value via `let copy = t`");
    assert!(
        err.diagnostics.iter().any(|d| {
            d.symbol == "dup"
                && d.message
                    .contains("cannot copy or read linear `must` value `t: Ticket`")
        }),
        "unexpected diags: {:?}",
        err.diagnostics
    );

    let field_read_src = r#"
must record Ticket
  id: Int
end
extern function finish(take ticket: Ticket) returns Int
function peekField() returns Int
do
  let t = Ticket(id: 1)
  let x = t.id
  let _ = finish(take t)
  return x
end
"#;
    let err_field = check_module(&parse_module(field_read_src).expect("parse"))
        .expect_err("must reject reading field off linear `must` local without transfer");
    assert!(
        err_field.diagnostics.iter().any(|d| {
            d.symbol == "peekField"
                && d.message
                    .contains("cannot copy or read linear `must` value `t: Ticket`")
        }),
        "unexpected diags: {:?}",
        err_field.diagnostics
    );

    let valid_transfers = r#"
must record Ticket
  id: Int
end
extern function finish(take ticket: Ticket) returns Int
function forward(take ticket: Ticket) returns Ticket
do
  return ticket
end
function branchTransfer(cond: Bool) returns Int
do
  let t = Ticket(id: 1)
  let t2 = forward(take t)
  if cond
    return finish(take t2)
  else
    return finish(take t2)
  end
end
"#;
    check_module(&parse_module(valid_transfers).expect("parse"))
        .expect("valid `take` and `return` transfers of `must` values should pass");
}

#[test]
fn rejects_secret_leak_to_ffi_and_hw_sinks() {
    for effect in ["ffi", "hw"] {
        let src = format!(
            "extern function sink(secret: Secret<Int>) returns Unit effects [{effect}]\n\
             function leak(secret: Secret<Int>) returns Unit\n\
               effects [{effect}]\n\
             do\n\
               sink(secret)\n\
               return\n\
             end\n"
        );
        let err = check_module(&parse_module(&src).expect("parse"))
            .expect_err("must reject Secret flowing to ffi/hw sink")
            .diagnostics;
        assert!(
            err.iter()
                .any(|d| d.symbol == "leak" && d.message.contains("information-flow violation")),
            "effect `{effect}`: unexpected diags: {err:?}"
        );
    }
}
