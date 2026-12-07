use sal_codegen::{EmitTarget, compile_module_native, emit_module};
use sal_core::{check_module, parse_module};

#[test]
fn executes_bank_natively_via_cranelift() {
    let src = include_str!("../../../examples/bank.sal");
    let module = parse_module(src).expect("parse bank.sal");
    check_module(&module).expect("check bank.sal");

    let compiled = compile_module_native(&module).expect("compile native");
    assert_eq!(compiled.call_i64("transferDemo", &[1000, 250]).unwrap(), 250);
    assert_eq!(compiled.call_i64("transferDemo", &[100, 250]).unwrap(), -2);
    assert_eq!(compiled.call_i64("transferDemo", &[100, -5]).unwrap(), -1);
    assert_eq!(compiled.call_i64("fibonacci", &[40]).unwrap(), 102_334_155);
}

#[test]
fn executes_plc_interlock_natively() {
    let src = include_str!("../../../examples/plc_interlock.sal");
    let module = parse_module(src).expect("parse plc_interlock.sal");
    check_module(&module).expect("check plc_interlock.sal");

    let compiled = compile_module_native(&module).expect("compile native");
    // E-stop active => motor MUST stay off
    assert_eq!(
        compiled
            .call_i64("pressMotorAllowed", &[1, 1, 1, 50, 100])
            .unwrap(),
        0
    );
    // Overpressure => motor MUST stay off
    assert_eq!(
        compiled
            .call_i64("pressMotorAllowed", &[0, 1, 1, 120, 100])
            .unwrap(),
        0
    );
    // Safe + guard closed + start pressed => motor runs
    assert_eq!(
        compiled
            .call_i64("pressMotorAllowed", &[0, 1, 1, 80, 100])
            .unwrap(),
        1
    );
}

#[test]
fn emits_all_six_targets() {
    let bank = parse_module(include_str!("../../../examples/bank.sal")).unwrap();
    let plc = parse_module(include_str!("../../../examples/plc_interlock.sal")).unwrap();

    let c_out = emit_module(&bank, EmitTarget::C).expect("emit C");
    assert!(c_out.contains("Account *restrict from"));
    assert!(c_out.contains("int64_t applyTransfer"));

    let rs_out = emit_module(&bank, EmitTarget::Rust).expect("emit Rust");
    assert!(rs_out.contains("from: &mut Account"));

    let swift_out = emit_module(&bank, EmitTarget::Swift).expect("emit Swift");
    assert!(swift_out.contains("from: inout Account"));

    let kt_out = emit_module(&bank, EmitTarget::Kotlin).expect("emit Kotlin");
    assert!(kt_out.contains("data class Account"));

    let js_out = emit_module(&bank, EmitTarget::Js).expect("emit JS");
    assert!(js_out.contains("export function transferDemo"));

    let st_out = emit_module(&plc, EmitTarget::St).expect("emit ST");
    assert!(st_out.contains("FUNCTION pressScan : PressOutputs"));
    assert!(st_out.contains("END_FUNCTION"));
}
