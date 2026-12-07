use super::{TARGETS, project};
use crate::gen_ast::{generate_ast_program, render_ast_program};
use crate::metamorphic::{checked, compare_int, jit_outcome};
use crate::rng::Rng;
use crate::sal_interp::eval_checked_module;
use sal_codegen::{compile_module_native, compile_module_wasm, emit_module};
use sal_core::{Module, pretty_print_module};
use sal_sace::SalAdapter;
use serde_json::Value;
use std::collections::BTreeMap;

fn wasm_bytes(module: &Module) -> Result<(Vec<u8>, String), String> {
    let artifact = compile_module_wasm(module).map_err(|error| error.to_string())?;
    Ok((artifact.bytes, artifact.js_loader))
}

fn differing_targets(
    baseline: &Module,
    repeated: &Module,
    permuted: &Module,
    projected: &Module,
) -> Result<Vec<String>, String> {
    let mut differences = Vec::new();
    let expected = wasm_bytes(baseline)?;
    for (label, module) in [
        ("repeated", repeated),
        ("declaration order", permuted),
        ("SACE insertion order", projected),
    ] {
        if wasm_bytes(module)? != expected {
            differences.push(format!("WASM ({label})"));
        }
    }
    for target in TARGETS {
        let expected = emit_module(baseline, target)
            .map_err(|error| format!("{target:?} baseline: {error}"))?;
        for (label, module) in [
            ("repeated", repeated),
            ("declaration order", permuted),
            ("SACE insertion order", projected),
        ] {
            let emitted = emit_module(module, target)
                .map_err(|error| format!("{target:?} ({label}): {error}"))?;
            if emitted != expected {
                differences.push(format!("{target:?} ({label})"));
            }
        }
    }
    Ok(differences)
}

/// Check identical WASM bytes, loader, and source output under repeated compilation
/// and permutations of declarations and SACE ingestion order.
///
/// # Errors
/// Returns the failing seed and backend names or a compilation error.
pub fn check_compiler_determinism(seed: u64, count: usize) -> Result<usize, String> {
    let mut rng = Rng::new(seed);
    let mut first_failure = None;
    for index in 0..count {
        // Int32 arithmetic is supported by all seven source emitters, including WGSL.
        let first = format!(
            "function firstValue() returns Int32 do return {} as Int32 end\n",
            rng.range_i64(1, 100)
        );
        let second = format!(
            "function secondValue() returns Int32 do return {} as Int32 end\n",
            rng.range_i64(101, 200)
        );
        let entry = "function entry() returns Int32 do return firstValue() + secondValue() end\n";
        let source = format!("{first}{second}{entry}");
        let baseline = checked(&source)?;
        let repeated = checked(&source)?;
        let permuted = checked(&format!("{second}{first}{entry}"))?;
        let snapshot = SalAdapter::import_map(&BTreeMap::from([
            ("a.sal".into(), second),
            ("b.sal".into(), first),
            ("entry.sal".into(), entry.into()),
        ]))?;
        let projected = checked(&project(&snapshot)?)?;
        let differences =
            differing_targets(&baseline, &repeated, &permuted, &projected).map_err(|error| {
                format!("determinism case {index}, seed {seed:#018x}: {error}\n{source}")
            })?;
        if !differences.is_empty() && first_failure.is_none() {
            first_failure = Some(format!(
                "determinism case {index}, seed {seed:#018x}: {} changed bytes\n{source}",
                differences.join(", ")
            ));
        }
    }
    first_failure.map_or(Ok(count), Err)
}

fn strip_spans(value: &mut Value) {
    match value {
        Value::Array(values) => values.iter_mut().for_each(strip_spans),
        Value::Object(fields) => {
            // Named span fields and tuple-variant spans share this serialized shape.
            if fields.len() == 2 && fields.contains_key("line") && fields.contains_key("col") {
                *value = Value::Null;
            } else {
                fields.values_mut().for_each(strip_spans);
            }
        }
        _ => {}
    }
}

fn spanless_ast(module: &Module) -> Result<Value, String> {
    let mut value = serde_json::to_value(module).map_err(|error| error.to_string())?;
    strip_spans(&mut value);
    Ok(value)
}

fn compare_roundtrip(original: &Module, candidate: &Module) -> Result<(), String> {
    let mut differences = Vec::new();
    if spanless_ast(original)? != spanless_ast(candidate)? {
        differences.push("AST".to_string());
    }
    if wasm_bytes(original)? != wasm_bytes(candidate)? {
        differences.push("WASM".to_string());
    }
    for target in TARGETS {
        // Equal unsupported diagnostics also require the same target and construct.
        if emit_module(original, target) != emit_module(candidate, target) {
            differences.push(format!("{target:?}"));
        }
    }
    let expected = eval_checked_module(original, "entry", 100_000)?;
    let actual = eval_checked_module(candidate, "entry", 100_000)?;
    if expected != actual {
        differences.push(format!("interpreter {expected:?} became {actual:?}"));
    }
    let run = |module| {
        let jit = compile_module_native(module).map_err(|error| error.to_string())?;
        jit_outcome(jit.call_i64("entry", &[]))
    };
    let before = run(original)?;
    let after = run(candidate)?;
    compare_int(&expected, &before).map_err(|error| format!("original JIT: {error}"))?;
    compare_int(&actual, &after).map_err(|error| format!("round-trip JIT: {error}"))?;
    if before != after {
        differences.push(format!("JIT {before:?} became {after:?}"));
    }
    if differences.is_empty() {
        Ok(())
    } else {
        Err(format!("changed {}", differences.join(", ")))
    }
}

fn roundtrip(source: &str) -> Result<(), String> {
    let module = checked(source)?;
    let formatted = pretty_print_module(&module);
    let snapshot = SalAdapter::import_source("roundtrip.sal", source)?;
    let exported = project(&snapshot)?;
    let mut failures = Vec::new();
    for (label, text) in [("formatter", formatted), ("SACE", exported)] {
        let result = checked(&text).and_then(|candidate| {
            if pretty_print_module(&candidate).trim_end() != text.trim_end() {
                return Err("second format changed text".into());
            }
            compare_roundtrip(&module, &candidate)
        });
        if let Err(error) = result {
            failures.push(format!("{label}: {error}"));
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures.join("\n"))
    }
}

/// Round-trip generated rich SAL and focused precedence probes through the
/// canonical formatter and SAL's in-process SACE import/project API.
///
/// # Errors
/// Returns failing probes and the first failing generated case with its seed.
pub fn check_roundtrip_idempotency(seed: u64, count: usize) -> Result<usize, String> {
    let mut failures = Vec::new();
    for (label, source) in [
        (
            "arithmetic grouping",
            "function entry() returns Int do return (1 + 2) * 3 end\n",
        ),
        (
            "cast before less-than",
            "function entry() returns Int do\nlet x = 1\nif (x as Int) < 2\nreturn 1\nelse\nreturn 0\nend\nend\n",
        ),
    ] {
        if let Err(error) = roundtrip(source) {
            failures.push(format!("{label}: {error}\n{source}"));
        }
    }

    let mut seeds = Rng::new(seed);
    let mut generated_failures = 0;
    let mut first_failure = None;
    for index in 0..count {
        let case_seed = seeds.next_u64();
        let program = generate_ast_program(&mut Rng::new(case_seed), case_seed, index % 2 == 1);
        let source = render_ast_program(&program);
        if let Err(error) = roundtrip(&source) {
            generated_failures += 1;
            first_failure.get_or_insert_with(|| {
                format!("case {index}, seed {case_seed:#018x}: {error}\nOriginal:\n{source}")
            });
        }
    }
    if let Some(first) = first_failure {
        failures.push(format!(
            "{generated_failures}/{count} generated round trips failed. First {first}"
        ));
    }
    if failures.is_empty() {
        Ok(count)
    } else {
        Err(failures.join("\n"))
    }
}
