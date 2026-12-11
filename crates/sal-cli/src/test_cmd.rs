//! `sal test [--filter <substr>] <file.sal>`: parse and type-check a module, then run every
//! `test "name" ... end` item natively through the Cranelift JIT, one status line per test.
//!
//! Each test is isolated: a failing `assert` / `assertEq` or runtime trap in one test is
//! reported as `FAIL` without stopping the others. The process exits successfully iff no
//! selected test failed (an empty selection is not a failure).

use super::{load_and_check, usage};
use sal_codegen::jit::run_module_tests_native;
use sal_core::Module;
use sal_core::ast::{Item, qualify};
use std::process::ExitCode;

/// Parsed `sal test` arguments.
struct TestRequest<'a> {
    filter: Option<&'a str>,
    input: &'a str,
}

/// Parses `[--filter <substr> | --filter=<substr>] <file.sal>`.
fn parse_test_args(args: &[String]) -> Result<TestRequest<'_>, ExitCode> {
    let mut filter = None;
    let mut input = None;
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        if arg == "--filter" {
            let Some(value) = iter.next() else {
                eprintln!("`--filter` requires a substring argument");
                return Err(ExitCode::FAILURE);
            };
            filter = Some(value.as_str());
        } else if let Some(value) = arg.strip_prefix("--filter=") {
            filter = Some(value);
        } else if arg.starts_with("--") {
            eprintln!("unknown `sal test` flag `{arg}`");
            usage();
            return Err(ExitCode::FAILURE);
        } else if input.replace(arg.as_str()).is_some() {
            eprintln!("`sal test` takes exactly one input file");
            usage();
            return Err(ExitCode::FAILURE);
        }
    }
    let Some(input) = input else {
        usage();
        return Err(ExitCode::FAILURE);
    };
    Ok(TestRequest { filter, input })
}

/// Drops every `test` item whose qualified name does not contain `filter`.
/// Returns `(total, selected)` test counts.
fn select_tests(module: &mut Module, filter: Option<&str>) -> (usize, usize) {
    let is_test = |item: &Item| matches!(item, Item::Test(_));
    let total = module.items.iter().filter(|item| is_test(item)).count();
    if let Some(needle) = filter {
        module.items.retain(|item| match item {
            Item::Test(test) => qualify(&test.namespace, &test.name).contains(needle),
            _ => true,
        });
    }
    let selected = module.items.iter().filter(|item| is_test(item)).count();
    (total, selected)
}

/// Strips the runner's redundant ``test `name` failed: `` prefix from a failure message.
fn failure_reason<'a>(name: &str, message: &'a str) -> &'a str {
    let prefix = format!("test `{name}` failed: ");
    message.strip_prefix(prefix.as_str()).map_or(message, |reason| reason)
}

/// Entry point for `sal test`.
pub(crate) fn cmd_test(args: &[String]) -> ExitCode {
    let Ok(req) = parse_test_args(args) else {
        return ExitCode::FAILURE;
    };
    let Ok((mut module, _check_us)) = load_and_check(req.input) else {
        return ExitCode::FAILURE;
    };
    let (total, selected) = select_tests(&mut module, req.filter);
    if total == 0 {
        println!("no tests found in `{}`", req.input);
        println!("0 passed, 0 failed");
        return ExitCode::SUCCESS;
    }
    if selected == 0 {
        let needle = req.filter.map_or("", |f| f);
        println!("no tests match filter `{needle}` ({total} test(s) in `{}`)", req.input);
        println!("0 passed, 0 failed, {total} filtered out");
        return ExitCode::SUCCESS;
    }
    let outcomes = match run_module_tests_native(&module) {
        Ok(outcomes) => outcomes,
        Err(e) => {
            eprintln!("native codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    println!("running {selected} test(s) from `{}`", req.input);
    let mut failed = 0usize;
    for (name, outcome) in &outcomes {
        match outcome {
            Ok(()) => println!("PASS {name}"),
            Err(message) => {
                failed += 1;
                println!("FAIL {name}: {}", failure_reason(name, message));
            }
        }
    }
    let passed = outcomes.len() - failed;
    let filtered = total - selected;
    if filtered == 0 {
        println!("{passed} passed, {failed} failed");
    } else {
        println!("{passed} passed, {failed} failed, {filtered} filtered out");
    }
    if failed == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
