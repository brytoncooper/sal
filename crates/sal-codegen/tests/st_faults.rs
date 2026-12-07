use sal_codegen::{EmitTarget, emit_module};
use sal_core::{check_module, parse_module};

#[test]
fn checked_faults_stop_nested_calls_before_their_results_are_used() {
    let module = parse_module(
        "function quotient(leftOperand: Int, rightOperand: Int) returns Int do
           return leftOperand / rightOperand
         end
         function entry() returns Int do
           return quotient(1, 0) + quotient(2, 1)
         end",
    )
    .expect("parse module");
    check_module(&module).expect("check module");
    let st = emit_module(&module, EmitTarget::St).expect("emit ST");
    let fault_parameters = "VAR_IN_OUT\n    SAL_FAULT : BOOL;\n    SAL_FAULT_CODE : DINT;\nEND_VAR";
    assert_eq!(st.matches(fault_parameters).count(), 4, "{st}");
    assert!(
        st.contains("SAL_DIV_LINT(leftOperand, rightOperand, SAL_FAULT, SAL_FAULT_CODE)"),
        "{st}"
    );
    assert!(st.contains("SAL_FAULT_CODE := 2;"), "{st}");
    let (_, entry) = st.split_once("FUNCTION entry : LINT").expect("entry");
    let (_, after_first_call) = entry
        .split_once("quotient(1, 0, SAL_FAULT, SAL_FAULT_CODE);")
        .expect("first call");
    assert!(
        after_first_call
            .trim_start()
            .starts_with("IF SAL_FAULT THEN RETURN; END_IF;"),
        "{st}"
    );
    assert!(
        after_first_call.contains("quotient(2, 1, SAL_FAULT, SAL_FAULT_CODE)"),
        "{st}"
    );
}

#[test]
fn checked_casts_and_loop_conditions_are_guarded_in_place() {
    let module = parse_module(
        "function narrow(value: Float) returns Int do
           return value as Int
         end
         function entry() returns Int do
           let mut value: Float = 2.5
           while narrow(value) > 0 and narrow(value) < 4
             value = value - 1.0
           end
           return 0
         end",
    )
    .expect("parse module");
    check_module(&module).expect("check module");
    let st = emit_module(&module, EmitTarget::St).expect("emit ST");
    assert!(st.contains("SAL_LREAL_TO_LINT := TRUNC(v);"), "{st}");
    assert!(st.contains("SAL_FAULT_CODE := 3;"), "{st}");
    let (_, body) = st.split_once("WHILE TRUE DO").expect("loop");
    let (_, first) = body
        .split_once("narrow(value, SAL_FAULT, SAL_FAULT_CODE);")
        .expect("left operand");
    let (_, guarded) = first
        .split_once("IF SAL_FAULT THEN RETURN; END_IF;")
        .expect("guard");
    let (_, right) = guarded
        .split_once("IF SAL_TEMP_")
        .expect("conditional right operand");
    assert!(
        right.contains("narrow(value, SAL_FAULT, SAL_FAULT_CODE);"),
        "{st}"
    );
    assert!(right.contains("THEN EXIT; END_IF;"), "{st}");
}

#[test]
fn hoisted_calls_preserve_reads_before_edit_arguments_run() {
    let module = parse_module(
        "function bump(edit counter: Int) returns Int do
           counter = counter + 1
           return counter
         end
         function entry() returns Int do
           let mut counter: Int = 1
           return counter + bump(edit counter)
         end",
    )
    .expect("parse module");
    check_module(&module).expect("check module");
    let st = emit_module(&module, EmitTarget::St).expect("emit ST");
    let (_, entry) = st.split_once("FUNCTION entry : LINT").expect("entry");
    let (before, after) = entry
        .split_once(" := bump(counter, SAL_FAULT, SAL_FAULT_CODE);")
        .expect("editing call");
    assert!(before.contains("SAL_TEMP_1 := counter;"), "{st}");
    assert!(
        after.contains("SAL_ADD_LINT(SAL_TEMP_1, SAL_TEMP_0, SAL_FAULT, SAL_FAULT_CODE)"),
        "{st}"
    );
}
