mod common;

use common::{TempDir, check_sal};
use sal_codegen::aot::{link_c_harness, link_static_lib};
use sal_codegen::compile_module_object;
use std::fs;
use std::process::Command;

fn assert_valid_object_header(bytes: &[u8]) {
    assert!(bytes.len() >= 16, "object file unexpectedly short: {} bytes", bytes.len());
    if cfg!(target_os = "macos") {
        assert_eq!(
            &bytes[..4],
            &[0xcf, 0xfa, 0xed, 0xfe],
            "expected 64-bit Mach-O little-endian magic (0xcffaedfe), got {:02x?}",
            &bytes[..4]
        );
    } else if cfg!(target_os = "linux") {
        assert_eq!(
            &bytes[..4],
            b"\x7fELF",
            "expected ELF magic (\\x7fELF), got {:02x?}",
            &bytes[..4]
        );
    }
}

#[test]
fn emits_valid_native_objects_for_bank_and_plc() {
    let bank_mod = check_sal(include_str!("../../../examples/bank.sal"));
    let bank_obj = compile_module_object(&bank_mod).expect("compile bank.sal to .o");
    assert_valid_object_header(&bank_obj.object_bytes);
    assert!(!bank_obj.target_triple.is_empty());
    assert!(bank_obj.exports.contains(&"applyTransfer".to_string()));
    assert!(bank_obj.exports.contains(&"transferDemo".to_string()));
    assert!(bank_obj.exports.contains(&"fibonacci".to_string()));

    let plc_mod = check_sal(include_str!("../../../examples/plc_interlock.sal"));
    let plc_obj = compile_module_object(&plc_mod).expect("compile plc_interlock.sal to .o");
    assert_valid_object_header(&plc_obj.object_bytes);
    assert!(plc_obj.exports.contains(&"pressScan".to_string()));
    assert!(plc_obj.exports.contains(&"pressMotorAllowed".to_string()));
}

#[test]
fn links_and_runs_standalone_native_bank_executable() {
    let bank_mod = check_sal(include_str!("../../../examples/bank.sal"));
    let bank_obj = compile_module_object(&bank_mod).expect("compile bank.sal to .o");
    assert_valid_object_header(&bank_obj.object_bytes);

    let tmp = TempDir::new("aot_bank_exe");
    let obj_path = tmp.path().join("bank.o");
    let archive_path = tmp.path().join("libbank.a");
    let exe_path = tmp.path().join("bank_runner");

    fs::write(&obj_path, &bank_obj.object_bytes).expect("write bank.o");

    link_static_lib(&obj_path, &archive_path).expect("ar rcs libbank.a");
    let archive_bytes = fs::read(&archive_path).expect("read libbank.a");
    assert!(
        archive_bytes.starts_with(b"!<arch>\n"),
        "expected valid Unix ar archive header"
    );

    let c_main = r#"
#include <stdint.h>
#include <stdio.h>
extern int64_t transferDemo(int64_t, int64_t);
extern int64_t fibonacci(int64_t);
int main(void) {
    int64_t t = transferDemo(1000, 250);
    int64_t f = fibonacci(40);
    printf("%lld %lld", (long long)t, (long long)f);
    return 0;
}
"#;
    link_c_harness(&obj_path, c_main, &exe_path).expect("link standalone native executable");

    let output = Command::new(&exe_path)
        .output()
        .expect("execute standalone native binary");
    assert!(
        output.status.success(),
        "standalone binary exited with {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf-8 stdout");
    assert_eq!(stdout, "250 102334155");
    eprintln!(
        "bank.o: {} bytes | target: {} | standalone stdout: {:?}",
        bank_obj.object_bytes.len(),
        bank_obj.target_triple,
        stdout
    );
}
