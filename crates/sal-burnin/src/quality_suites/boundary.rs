use super::TARGETS;
use crate::metamorphic::{checked, compare_int, jit_outcome, wasm_outcome};
use crate::sal_interp::{
    EvalOutcome, EvalValue, SalFault, eval_checked_module, eval_checked_module_with_args,
};
use sal_codegen::wasm::run_wasm_with_runtime;
use sal_codegen::{EmitError, WasmError, compile_module_native, compile_module_wasm, emit_module};
use sal_core::{DEC_MAX_COEFF, Module};

fn int_source(body: &str) -> String {
    format!("function entry() returns Int effects none do\n{body}\nend\n")
}

fn emit_boundaries(module: &Module, expected: Option<i64>) -> Result<(), String> {
    use crate::diff_emit::{validate_wgsl_parity, verify_emitted_targets};
    use sal_codegen::EmitTarget;

    let mut all_host_targets = true;
    for target in TARGETS {
        match emit_module(module, target) {
            Ok(source) if source.contains("entry") => {
                if target == EmitTarget::Wgsl {
                    validate_wgsl_parity(module, &source, "entry", true, "phase0_boundary")
                        .map_err(|(kind, detail)| format!("{kind}: {detail}"))?;
                }
            }
            Ok(_) => return Err(format!("{target:?} emitted no entry")),
            // Targets may deliberately exclude heap, Decimal, or wide integers.
            Err(EmitError::Unsupported { .. }) if target != EmitTarget::Wgsl => {
                all_host_targets = false;
            }
            Err(EmitError::Unsupported { .. }) => {}
        }
    }
    if let Some(expected) = expected
        && all_host_targets
    {
        verify_emitted_targets(module, expected, true, "phase0_boundary")
            .map_err(|(kind, detail)| format!("{kind}: {detail}"))?;
    }
    Ok(())
}

fn integer_case(source: &str, expected: &EvalOutcome, heap: bool) -> Result<(), String> {
    let module = checked(source)?;
    let actual = eval_checked_module(&module, "entry", 100_000)?;
    if &actual != expected {
        return Err(format!(
            "interpreter: expected {expected:?}, got {actual:?}"
        ));
    }
    let jit = compile_module_native(&module).map_err(|error| format!("JIT compile: {error}"))?;
    compare_int(expected, &jit_outcome(jit.call_i64("entry", &[]))?)
        .map_err(|error| format!("JIT: {error}"))?;
    match compile_module_wasm(&module) {
        Ok(artifact) => {
            let actual = wasm_outcome(run_wasm_with_runtime(&artifact.bytes, "entry", &[]))?;
            compare_int(expected, &actual).map_err(|error| format!("WASM: {error}"))?;
        }
        Err(WasmError::Lower { message, .. })
            if heap
                && [
                    "unknown call target `stringLength`",
                    "unknown call target `listNew`",
                    "unknown call target `mapNew`",
                    "`listNew` needs the SAL heap runtime (`Own` boxes, containers, `List` slices, `StrSlice`), which WebAssembly 1.0 builds do not link",
                    "`mapNew` needs the SAL heap runtime (`Own` boxes, containers, `List` slices, `StrSlice`), which WebAssembly 1.0 builds do not link",
                    "unsupported local binding type `Bytes` for `bytes` in WebAssembly 1.0",
                ]
                .contains(&message.as_str()) =>
        {
            // Stage 0 WASM currently excludes these heap and string operations.
        }
        Err(error) => return Err(format!("WASM compile: {error}")),
    }
    let value = match expected {
        EvalOutcome::Value(EvalValue::Int(value)) => Some(*value),
        _ => None,
    };
    emit_boundaries(&module, value)
}

fn same_float(expected: f64, actual: f64) -> bool {
    if expected.is_nan() {
        actual.is_nan()
    } else {
        expected.to_bits() == actual.to_bits()
    }
}

fn check_floats() -> Result<usize, String> {
    let module =
        checked("function entry(value: Float64) returns Float64 do return value * 1.0 end\n")?;
    let jit = compile_module_native(&module).map_err(|error| error.to_string())?;
    let wasm = compile_module_wasm(&module).map_err(|error| error.to_string())?;
    let inputs = [
        -0.0,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(1),
        -f64::from_bits(1),
    ];
    for input in inputs {
        let actual =
            eval_checked_module_with_args(&module, "entry", &[EvalValue::Float64(input)], 100_000)?;
        let EvalOutcome::Value(EvalValue::Float64(interpreted)) = actual else {
            return Err(format!(
                "Float64 input {input:?}: interpreter returned {actual:?}"
            ));
        };
        let native = jit
            .call_f64("entry", &[input])
            .map_err(|error| error.to_string())?;
        let bits = run_wasm_with_runtime(
            &wasm.bytes,
            "entry",
            &[i64::from_ne_bytes(input.to_ne_bytes())],
        )
        .map_err(|error| error.to_string())?;
        let wasm_value = f64::from_ne_bytes(bits.to_ne_bytes());
        for (backend, actual) in [
            ("interpreter", interpreted),
            ("JIT", native),
            ("WASM", wasm_value),
        ] {
            if !same_float(input, actual) {
                return Err(format!(
                    "{backend}: Float64 {:#018x} became {:#018x}",
                    input.to_bits(),
                    actual.to_bits()
                ));
            }
        }
    }
    emit_boundaries(&module, None)?;
    Ok(inputs.len())
}

fn width_cases() -> [(&'static str, String, EvalOutcome, bool); 7] {
    let value = |value| EvalOutcome::Value(EvalValue::Int(value));
    [
        (
            "Int minimum",
            int_source("return -9223372036854775808"),
            value(i64::MIN),
            false,
        ),
        (
            "Int maximum",
            int_source("return 9223372036854775807"),
            value(i64::MAX),
            false,
        ),
        (
            "Int overflow",
            int_source("let x: Int = 9223372036854775807\nreturn x + 1"),
            EvalOutcome::Fault(SalFault::Overflow),
            false,
        ),
        (
            "UInt64 maximum",
            int_source(
                "let x: UInt64 = 18446744073709551615\nlet one: UInt64 = 1\n\
             if x > x - one\nreturn 1\nelse\nreturn 0\nend",
            ),
            value(1),
            false,
        ),
        (
            "Int8 minimum and maximum",
            int_source(
                "let small: Int8 = -128\nlet large: Int8 = 127\n\
             return (small as Int) * 1000 + (large as Int)",
            ),
            value(-127_873),
            false,
        ),
        (
            "UInt8 minimum and maximum",
            int_source(
                "let small: UInt8 = 0\nlet large: UInt8 = 255\n\
             return (small as Int) * 1000 + (large as Int)",
            ),
            value(255),
            false,
        ),
        (
            "UInt8 overflow",
            int_source("let x: UInt8 = 255\nlet one: UInt8 = 1\nreturn (x + one) as Int"),
            EvalOutcome::Fault(SalFault::Overflow),
            false,
        ),
    ]
}

fn decimal_and_heap_cases() -> [(&'static str, String, EvalOutcome, bool); 8] {
    let value = |value| EvalOutcome::Value(EvalValue::Int(value));
    [
        ("Decimal coefficient bounds", int_source(&format!(
            "let greatest: Decimal = {DEC_MAX_COEFF}.0\nlet least = -greatest\n\
             let beyondInt: Decimal = 18446744073709551615.0\n\
             if greatest > beyondInt and least < -beyondInt and greatest + least == 0.0\n\
             return 1\nelse\nreturn 0\nend")), value(1), false),
        ("Decimal scale 28", int_source(
            "let tiny: Decimal = 0.0000000000000000000000000001\n\
             return decimalScale(tiny) * 100 + decimalMantissa(tiny)"), value(2801), false),
        ("Decimal rejects inexact scale", int_source(
            "let tiny: Decimal = 0.0000000000000000000000000001\n\
             let half: Decimal = 0.5\nlet inexact = tiny * half\nreturn decimalScale(inexact)"),
             EvalOutcome::Fault(SalFault::Overflow), false),
        ("Decimal casts truncate toward zero", int_source(
            "let positive: Decimal = 1.9\nlet negative: Decimal = -1.9\n\
             return (positive as Int) * 10 + (negative as Int)"), value(9), false),
        ("UTF-8 string bytes", int_source(
            "return stringLength(\"\") + stringLength(\"🙂🌍\") * 1000 + stringByteAt(\"🙂\", 0)"),
            value(8240), true),
        ("empty List", "function entry() returns Int effects [alloc] do\n\
            let list = listNew()\nlet size = listLength(list)\nlet dropped = listDrop(list)\nreturn size\nend\n".into(),
            value(0), true),
        ("empty Map", "function entry() returns Int effects [alloc] do\n\
            let table = mapNew()\nlet size = mapLength(table)\nlet dropped = mapDrop(table)\nreturn size\nend\n".into(),
            value(0), true),
        ("empty Bytes", "extern function sal_rt_bytes_drop(handle: Bytes) returns Int effects [alloc]\nfunction entry() returns Int effects [alloc] do\n\
            let bytes: Bytes = bytesNew()\nlet size = bytesLength(bytes)\nlet dropped = sal_rt_bytes_drop(bytes)\nreturn size\nend\n".into(),
            value(0), true),
    ]
}

/// Check deterministic numeric and collection boundary probes.
///
/// # Errors
/// Returns the named cases where the interpreter, JIT, WASM, or emitter
/// disagrees with the asserted outcome or fails unexpectedly.
pub fn check_boundary_torture_matrix() -> Result<usize, String> {
    let mut count = 0;
    let mut failures = Vec::new();
    for (label, source, expected, heap) in width_cases().into_iter().chain(decimal_and_heap_cases())
    {
        count += 1;
        if let Err(error) = integer_case(&source, &expected, heap) {
            failures.push(format!("{label}: {error}\n{source}"));
        }
    }
    match check_floats() {
        Ok(cases) => count += cases,
        Err(error) => failures.push(format!("IEEE Float64: {error}")),
    }
    match check_int32_limits() {
        Ok(()) => count += 1,
        Err(error) => failures.push(format!("Int32 extremes: {error}")),
    }
    if failures.is_empty() {
        Ok(count)
    } else {
        Err(failures.join("\n"))
    }
}

// @sace-calls check_int32_limits
fn check_int32_limits() -> Result<(), String> {
    let module = checked(
        "function entry() returns Int32 do\nlet minimum: Int32 = -2147483648\nlet maximum: Int32 = 2147483647\nreturn minimum + maximum\nend\n",
    )?;
    let expected = EvalOutcome::Value(EvalValue::Int32(-1));
    let actual = eval_checked_module(&module, "entry", 100_000)?;
    if actual != expected {
        return Err(format!(
            "interpreter: expected {expected:?}, got {actual:?}"
        ));
    }
    let jit = compile_module_native(&module).map_err(|error| error.to_string())?;
    let native = jit
        .call_i32("entry", &[])
        .map_err(|error| error.to_string())?;
    let wasm = compile_module_wasm(&module).map_err(|error| error.to_string())?;
    let web =
        run_wasm_with_runtime(&wasm.bytes, "entry", &[]).map_err(|error| error.to_string())?;
    if native != -1 || web != -1 {
        return Err(format!(
            "expected -1, JIT returned {native}, WASM returned {web}"
        ));
    }
    emit_boundaries(&module, Some(-1))
}
