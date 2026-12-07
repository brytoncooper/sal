use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static CLI_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct CliTempDir(PathBuf);

impl Drop for CliTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn new_cli_temp_dir(tag: &str) -> CliTempDir {
    let n = CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "sal_cli_build_{}_{}_{}",
        tag,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    CliTempDir(dir)
}

#[test]
fn cli_builds_native_object_and_wasm_bundle() {
    let sal_bin = env!("CARGO_BIN_EXE_sal");
    let bank_sal = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/bank.sal");
    let tmp = new_cli_temp_dir("both");

    let native_out = tmp.0.join("bank.o");
    let native_run = Command::new(sal_bin)
        .args(["build", "--target", "native"])
        .arg(&bank_sal)
        .arg("-o")
        .arg(&native_out)
        .output()
        .expect("run sal build --target native");
    assert!(
        native_run.status.success(),
        "sal build native failed: {}",
        String::from_utf8_lossy(&native_run.stderr)
    );
    let native_bytes = fs::read(&native_out).expect("read bank.o");
    assert!(native_bytes.len() >= 16);
    let native_stdout = String::from_utf8_lossy(&native_run.stdout);
    assert!(native_stdout.contains("transferDemo"));
    assert!(native_stdout.contains("fibonacci"));

    let wasm_out = tmp.0.join("bank.wasm");
    let wasm_run = Command::new(sal_bin)
        .args(["build", "--target", "wasm"])
        .arg(&bank_sal)
        .arg("-o")
        .arg(&wasm_out)
        .output()
        .expect("run sal build --target wasm");
    assert!(
        wasm_run.status.success(),
        "sal build wasm failed: {}",
        String::from_utf8_lossy(&wasm_run.stderr)
    );
    let wasm_bytes = fs::read(&wasm_out).expect("read bank.wasm");
    assert!(wasm_bytes.starts_with(b"\0asm\x01\0\0\0"));
    let mjs_path = PathBuf::from(format!("{}.mjs", wasm_out.display()));
    let mjs_src = fs::read_to_string(&mjs_path).expect("read bank.wasm.mjs");
    assert!(mjs_src.contains("export async function instantiateSal"));
}
