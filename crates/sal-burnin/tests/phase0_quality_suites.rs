use sal_burnin::metamorphic::run_metamorphic_batch;
use sal_burnin::quality_suites::{
    check_adversarial_compiler_limits, check_boundary_torture_matrix, check_compiler_determinism,
    check_live_hotswap_execution, check_roundtrip_idempotency, run_adversarial_compiler_case,
};

#[test]
fn metamorphic_oracle() -> Result<(), String> {
    assert_eq!(run_metamorphic_batch(0x6d65_7461, 24)?, 24);
    Ok(())
}

#[test]
fn compiler_determinism() -> Result<(), String> {
    assert_eq!(check_compiler_determinism(0x6465_7465, 16)?, 16);
    Ok(())
}

#[test]
fn roundtrip_idempotency() -> Result<(), String> {
    assert_eq!(check_roundtrip_idempotency(0x0072_6f75_6e64, 128)?, 128);
    Ok(())
}

#[test]
fn boundary_torture_matrix() -> Result<(), String> {
    assert_eq!(check_boundary_torture_matrix()?, 22);
    Ok(())
}

#[test]
fn adversarial_compiler_limits() -> Result<(), String> {
    let executable = std::env::current_exe().map_err(|error| error.to_string())?;
    assert_eq!(check_adversarial_compiler_limits(&executable)?, 8);
    Ok(())
}

#[test]
fn adversarial_compiler_child() -> Result<(), String> {
    run_adversarial_compiler_case()
}

#[test]
fn live_hotswap_execution() -> Result<(), String> {
    assert_eq!(check_live_hotswap_execution()?, 4);
    Ok(())
}
