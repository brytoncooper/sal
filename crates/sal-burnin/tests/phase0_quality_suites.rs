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

#[cfg(unix)]
#[test]
fn boundary_torture_rejects_wrong_wgsl_readback() -> Result<(), String> {
    use sal_burnin::diff_exec::run_cmd_with_timeout;
    use std::fs;
    use std::os::unix::fs::PermissionsExt as _;
    use std::path::PathBuf;
    use std::process::Command;
    use std::time::Duration;

    struct Scratch(PathBuf);

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    let dir = std::env::temp_dir().join(format!("sal-boundary-wgsl-{}", std::process::id()));
    fs::create_dir(&dir).map_err(|error| error.to_string())?;
    let dir = Scratch(dir);
    let runner = dir.0.join("runner");
    fs::write(&runner, "#!/bin/sh\nprintf '%s\\n' 'RESULT=0 FAULT=0'\n")
        .and_then(|()| fs::set_permissions(&runner, fs::Permissions::from_mode(0o700)))
        .map_err(|error| error.to_string())?;

    let executable = std::env::current_exe().map_err(|error| error.to_string())?;
    let mut command = Command::new(executable);
    command
        .args(["--exact", "boundary_torture_matrix", "--nocapture"])
        .env("SAL_WGSL_RUNNER_BIN", runner)
        .env("SAL_NAGA_BIN", "");
    let output = run_cmd_with_timeout(&mut command, None, Duration::from_secs(60), "WGSL boundary")?;
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("emit_wgsl_exec_mismatch"), "{stderr}");
    Ok(())
}
