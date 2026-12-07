use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;

pub(super) fn write_mock_script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let path = dir.join(name);
    let script = format!("#!/bin/sh\n{body}\n");
    fs::write(&path, script.as_bytes()).expect("write mock script");
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).expect("chmod mock script");
    path
}

/// Run a fixture that tests binary-relative discovery without a host include override.
pub(super) fn rerun_without_matiec_include(test: &str) -> bool {
    if std::env::var_os("MATIEC_INCLUDE_PATH").is_none() {
        return false;
    }
    let result = Command::new(std::env::current_exe().expect("test executable"))
        .args(["--exact", test])
        .env_remove("MATIEC_INCLUDE_PATH")
        .output()
        .expect("re-run fixture without the external matiec override");
    assert!(
        result.status.success(),
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    true
}
