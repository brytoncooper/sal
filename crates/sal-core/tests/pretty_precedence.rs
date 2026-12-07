use sal_core::ast::{Item, Stmt};
use sal_core::parser::format_expr;
use sal_core::{parse_module, pretty_print_module};

#[test]
fn expression_grouping_survives_formatting() -> Result<(), Box<dyn std::error::Error>> {
    for (input, expected) in [
        ("(1 + 2) * 3", "(1 + 2) * 3"),
        ("10 - (3 - 1)", "10 - (3 - 1)"),
        ("(x as Int) < 2", "(x as Int) < 2"),
        ("(a / b) / c", "a / b / c"),
        ("a / (b / c)", "a / (b / c)"),
        ("x + (y as Int) < 2", "x + (y as Int) < 2"),
        ("(x as List<Int>) < y", "x as List<Int> < y"),
        ("(a == b) < c", "a == b < c"),
        ("a == (b < c)", "a == (b < c)"),
        ("not (a and b)", "not (a and b)"),
        ("-(-2)", "-(-2)"),
        ("-(-x)", "-(-x)"),
        ("-(1 as Int)", "-(1 as Int)"),
        ("-(1)", "-(1)"),
        ("(-x).get(0)", "(-x).get(0)"),
        ("(try x) as Int", "(try x) as Int"),
        ("(a + b) Meters", "(a + b) Meters"),
    ] {
        let source = format!("function probe() returns Int do return {input} end");
        let module = parse_module(&source)?;
        let [Item::Fn(function)] = module.items.as_slice() else {
            return Err("expected one function".into());
        };
        let [
            Stmt::Return {
                value: Some(expr), ..
            },
        ] = function.body.as_slice()
        else {
            return Err("expected one return expression".into());
        };
        assert_eq!(format_expr(expr), expected, "formatting {input}");
        let formatted = pretty_print_module(&module);
        assert_eq!(pretty_print_module(&parse_module(&formatted)?), formatted);
    }
    Ok(())
}
