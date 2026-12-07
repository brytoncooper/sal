use super::{
    FaultCase, check_fault_case, check_st_fault, compile_module_native, compile_module_wasm,
    node_available, run_wasm_with_runtime,
};
use crate::diff_emit::EntryInput;
use crate::diff_exec::{cc_available, rustc_available, swiftc_available};
use crate::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_sal_int_entry};
use sal_core::{check_module, parse_module};
use std::collections::BTreeSet;

#[test]
fn integer_cast_preserves_source_overflow() -> Result<(), String> {
    let case = FaultCase {
        label: "constant_cast_overflow",
        source: "function entry() returns Int do
                   return ((9223372036854775807 + 1 - 9223372036854775807) as Int8) as Int
                 end"
            .into(),
        fault: SalFault::Overflow,
        input: EntryInput::None,
        int32: false,
    };
    let mut verified = BTreeSet::new();
    let mut record = |backend| {
        verified.insert(backend);
    };
    let errors = check_fault_case(&case, &mut record);
    assert!(errors.is_empty(), "{}", errors.join("\n"));
    let st_unobservable = check_st_fault(&case, &mut record)?;

    assert!(verified.contains("interpreter"));
    assert!(verified.contains("jit"));
    assert_eq!(verified.contains("wasm"), node_available());
    assert_eq!(verified.contains("c11"), cc_available());
    assert_eq!(verified.contains("rust"), rustc_available());
    assert_eq!(verified.contains("swift"), swiftc_available());
    assert_eq!(verified.contains("st"), !st_unobservable);
    eprintln!("Observed integer overflow in {verified:?}");
    Ok(())
}

#[test]
fn integer_cast_does_not_narrow_source_operands() -> Result<(), String> {
    let source = "function entry() returns Int do
                    return ((128 - 1) as Int8) as Int
                  end";
    let module = parse_module(source).map_err(|error| format!("{error:?}"))?;
    check_module(&module).map_err(|error| format!("{error:?}"))?;
    assert_eq!(
        eval_sal_int_entry(source)?,
        EvalOutcome::Value(EvalValue::Int(127))
    );
    let jit = compile_module_native(&module).map_err(|error| format!("{error:?}"))?;
    assert_eq!(
        jit.call_i64("entry", &[])
            .map_err(|error| format!("{error:?}"))?,
        127
    );
    if node_available() {
        let wasm = compile_module_wasm(&module).map_err(|error| format!("{error:?}"))?;
        assert_eq!(
            run_wasm_with_runtime(&wasm.bytes, "entry", &[]).map_err(|error| format!("{error:?}"))?,
            127
        );
    }
    Ok(())
}
