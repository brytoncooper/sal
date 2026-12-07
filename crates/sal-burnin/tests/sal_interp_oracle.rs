//! Three-way differential checks for the checked AST interpreter.

mod sal_interp_cases;

use sal_burnin::gen_ast::{generate_ast_program, render_ast_program};
use sal_burnin::gen_ast_eval::{EvalTrap, eval_ast_program};
use sal_burnin::rng::Rng;
use sal_burnin::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_checked_module_with_args, eval_sal_int_entry, eval_sal_source};
use sal_codegen::jit::JitError;
use sal_codegen::wasm::{WasmError, run_wasm_with_runtime};
use sal_codegen::{compile_module_native, compile_module_wasm};
use sal_core::{Module, check_module, parse_module};
use std::process::Command;
use std::sync::Mutex;

static RUNTIME: Mutex<()> = Mutex::new(());

fn checked(source: &str) -> Module {
    let module = parse_module(source).unwrap_or_else(|e| panic!("{e}\n{source}"));
    check_module(&module).unwrap_or_else(|e| panic!("{:?}\n{source}", e.diagnostics));
    module
}

fn parity(source: &str, function: &str, expected: Option<i64>) {
    let module = checked(source);
    let native = compile_module_native(&module).unwrap_or_else(|e| panic!("{e}\n{source}"));
    let wasm = compile_module_wasm(&module).unwrap_or_else(|e| panic!("{e}\n{source}"));
    let jit_result = native.call_i64(function, &[]);
    let wasm_result = run_wasm_with_runtime(&wasm.bytes, function, &[]);
    if let Some(value) = expected {
        assert_eq!(jit_result.unwrap_or_else(|e| panic!("{e}\n{source}")), value, "{source}");
        assert_eq!(wasm_result.unwrap_or_else(|e| panic!("{e}\n{source}")), value, "{source}");
    } else {
        assert!(matches!(jit_result, Err(JitError::RuntimeTrap { .. })), "{jit_result:?}\n{source}");
        assert!(matches!(wasm_result, Err(WasmError::Trap { .. })), "{wasm_result:?}\n{source}");
    }
}

fn int(value: i64) -> EvalOutcome { EvalOutcome::Value(EvalValue::Int(value)) }

#[test]
fn generated_ast_agrees_with_reference_jit_and_wasm() {
    let _guard = RUNTIME.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    for seed in 0x5a1_a570_0000_0000..0x5a1_a570_0000_0040 {
        let program = generate_ast_program(&mut Rng::new(seed), seed, seed % 5 == 4);
        let source = render_ast_program(&program);
        let expected = eval_ast_program(&program);
        let outcome = match expected {
            Ok(n) => int(n),
            Err(EvalTrap::IntOverflow | EvalTrap::DecimalArith) => EvalOutcome::Fault(SalFault::Overflow),
            Err(EvalTrap::DivByZero) => EvalOutcome::Fault(SalFault::DivByZero),
            Err(EvalTrap::CastOverflow) => EvalOutcome::Fault(SalFault::CastOverflow),
            Err(EvalTrap::Internal) => panic!("generated reference failed for seed {seed:#x}"),
        };
        assert_eq!(eval_sal_int_entry(&source).expect("interpreted source"), outcome, "{seed:#x}\n{source}");
        parity(&source, "entry", expected.ok());
    }
    for (body, fault) in [
        ("let n = 9223372036854775807\n return n + 1", SalFault::Overflow),
        ("let zero = 0\n return 10 / zero", SalFault::DivByZero),
        ("let n = 128\n return (n as Int8) as Int", SalFault::CastOverflow),
    ] {
        let source = format!("function entry() returns Int\ndo\n {body}\nend");
        assert_eq!(eval_sal_int_entry(&source).expect("checked trap"), EvalOutcome::Fault(fault), "{source}");
        parity(&source, "entry", None);
    }
}

#[test]
fn array_bounds_fuel_and_contract_faults() {
    let module = checked("function entry(values: Array<Int, 1>) returns Int\ndo\n return arrayGet(values, 1)\nend");
    assert_eq!(
        eval_checked_module_with_args(&module, "entry", &[EvalValue::List(vec![EvalValue::Int(3)])], 100).expect("entry"),
        EvalOutcome::Fault(SalFault::Bounds)
    );
    let loop_source = "function entry() returns Int\ndo\n while true\n end\n return 0\nend";
    assert_eq!(eval_sal_source(loop_source, "entry", 100).expect("entry"), EvalOutcome::Fault(SalFault::FuelExhausted));
    let contract = "function entry() returns Int\n ensures result > 0\ndo\n return 0\nend";
    assert_eq!(eval_sal_int_entry(contract).expect("entry"), EvalOutcome::Fault(SalFault::Contract));
}

const PYTHON_DECIMAL: &str = r"
import decimal
import sys

d128 = decimal.Context(prec=34, Emin=-6143, Emax=6144, rounding=decimal.ROUND_HALF_EVEN, clamp=1)
exact = decimal.Context(prec=100)
for case in sys.argv[1:]:
    op, a, b = case.split()
    a, b = decimal.Decimal(a), decimal.Decimal(b)
    if op == 'lt':
        print(int(d128.compare(a, b) < 0))
        continue
    if op == 'div':
        print(format(d128.divide(a, b), 'f'))
        continue
    op = {'sub': 'subtract', 'mul': 'multiply'}.get(op, op)
    result = getattr(exact, op)(a, b).normalize(context=exact)
    rounded = getattr(d128, op)(a, b)
    sign, digits, exponent = result.as_tuple()
    if rounded != result or exponent < -28 or len(digits) + max(exponent, 0) > 34:
        print('overflow')
    else:
        print(format(result, 'f'))
";

fn python_decimal(cases: &[String]) -> Vec<String> {
    let output = Command::new("python3").args(["-c", PYTHON_DECIMAL]).args(cases).output().expect("start Python decimal oracle");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let lines: Vec<_> = String::from_utf8(output.stdout).expect("decimal oracle output").lines().map(str::to_owned).collect();
    assert_eq!(lines.len(), cases.len());
    lines
}

fn decimal_tuple(text: &str) -> (i128, u8) {
    let (whole, frac) = text.split_once('.').unwrap_or((text, ""));
    let frac = frac.trim_end_matches('0');
    (format!("{whole}{frac}").parse().expect("oracle coefficient"), u8::try_from(frac.len()).expect("oracle scale"))
}

#[test]
fn python_decimal128_cross_checks_exact_sal_operations() {
    let _guard = RUNTIME.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let mut rng = Rng::new(0xdec1_1280);
    let mut cases: Vec<_> = [
        "add 0.1 0.2",
        "sub 9999999999999999999999999999999999 9999999999999999999999999999999998",
        "add 9999999999999999999999999999999999 1",
        "sub -9999999999999999999999999999999999 1",
        "mul 0.0000000000000000000000000001 0.1",
        "mul 10000000000000000000000.5 2",
        "lt -10000000000000000000000.5 -10000000000000000000000",
        "lt 0.0000000000000000000000000001 0",
        "div 1 8",
    ].into_iter().map(str::to_owned).collect();
    for index in 0..64 {
        let op = ["add", "sub", "mul", "lt"][index % 4];
        let a = i64::try_from(rng.range(2_000_001)).expect("small RNG bound") - 1_000_000;
        let b = i64::try_from(rng.range(2_000_001)).expect("small RNG bound") - 1_000_000;
        cases.push(format!("{op} {a}.00001 {b}.000001"));
    }
    for (case, expected) in cases.iter().zip(python_decimal(&cases)) {
        let parts: Vec<_> = case.split_whitespace().collect();
        let (symbol, return_ty) = match parts[0] {
            "add" => ("+", "Decimal"),
            "sub" => ("-", "Decimal"),
            "mul" => ("*", "Decimal"),
            "lt" => ("<", "Bool"),
            "div" => ("/", "Decimal"),
            _ => unreachable!(),
        };
        let expr = format!("function value() returns {return_ty}\ndo\n let left: Decimal = {}\n let right: Decimal = {}\n return left {symbol} right\nend\n", parts[1], parts[2]);
        if parts[0] == "div" {
            assert_eq!(expected, "0.125");
            assert!(eval_sal_source(&expr, "value", 100_000).expect_err("SAL forbids Decimal division").contains("without explicit rounding"));
            continue;
        }
        let (want, body, scalar) = if parts[0] == "lt" {
            let boolean = expected == "1";
            (EvalOutcome::Value(EvalValue::Bool(boolean)), "if value()\n return 1\n end\n return 0".into(), Some(i64::from(boolean)))
        } else if expected == "overflow" {
            (EvalOutcome::Fault(SalFault::Overflow), "let number = value()\n return number as Int".into(), None)
        } else {
            let (n, scale) = decimal_tuple(&expected);
            (EvalOutcome::Value(EvalValue::Decimal(n, scale)), format!("let want: Decimal = {expected}\n if value() == want\n return 1\n end\n return 0"), Some(1))
        };
        assert_eq!(eval_sal_source(&expr, "value", 100_000).expect("checked decimal"), want, "{case}");
        parity(&format!("{expr}function entry() returns Int\ndo\n {body}\nend"), "entry", scalar);
    }
}
