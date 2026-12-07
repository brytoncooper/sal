use sal_burnin::diff_emit::verify_wgsl_value;
use sal_burnin::diff_exec::wgsl_runner_available;
use sal_burnin::sal_interp::{EvalOutcome, EvalValue, eval_checked_module};
use sal_core::{check_module, parse_module};

fn assert_wgsl_value(source: &str, entry: &str, expected: i32) {
    let module = parse_module(source).expect("parse WGSL fixture");
    check_module(&module).expect("check WGSL fixture");
    assert_eq!(
        eval_checked_module(&module, entry, 100_000).expect("interpret fixture"),
        EvalOutcome::Value(EvalValue::Int32(expected)),
    );
    if wgsl_runner_available() {
        verify_wgsl_value(&module, entry).expect("evaluate the emitted WGSL");
    }
}

#[test]
fn named_constructor_arguments_preserve_call_site_order() {
    let source = "\
record Cell
  v: Int32
end
record Pair
  first: Int32
  second: Int32
end
function bump(edit value: Int32) returns Int32 do
  value = value + (1 as Int32)
  return value
end
function entry() returns Int32 do
  let mut cell: Cell = Cell(v: (1 as Int32))
  let pair: Pair = Pair(second: bump(edit cell.v), first: cell.v)
  return pair.first
end
function nestedEntry() returns Int32 do
  let mut cell: Cell = Cell(v: (1 as Int32))
  return cell.v * (100 as Int32) + Pair(second: bump(edit cell.v), first: cell.v).first
end
";
    assert_wgsl_value(source, "entry", 2);
    assert_wgsl_value(source, "nestedEntry", 102);
}

#[test]
fn edit_wrapper_names_avoid_user_declarations_and_locals() {
    let source = "\
record Cell
  v: Int32
end
record sal_edit_bump_0_4Cell_1v_1
  v: Int32
end
function bump(edit value: Int32) returns Int32 do
  value = value + (1 as Int32)
  return value
end
function sal_edit_bump_0_4Cell_1v() returns Int32 do
  return (7 as Int32)
end
function entry() returns Int32 do
  let mut cell: Cell = Cell(v: (1 as Int32))
  let sal_edit_bump_0_4Cell_1v_2: Int32 = (11 as Int32)
  return bump(edit cell.v) + sal_edit_bump_0_4Cell_1v() + sal_edit_bump_0_4Cell_1v_2
end
";
    assert_wgsl_value(source, "entry", 20);
}
