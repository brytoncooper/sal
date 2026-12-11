#![allow(dead_code)]

use sal_core::ast::Module;
use sal_core::{check_module, parse_module};
use sal_emit::{EmitError, EmitTarget, emit_module};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new(label: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "sal_test_{label}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        Self(dir)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn check_sal(src: &str) -> Module {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    check_module(&module).unwrap_or_else(|e| panic!("check failed: {e}\n{src}"));
    module
}

pub fn node_available() -> bool {
    Command::new("node")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

pub fn assert_emit_unsupported(
    module: &Module,
    target: EmitTarget,
    expected_target: &str,
    substr: &str,
) {
    match emit_module(module, target) {
        Ok(out) => panic!("target `{expected_target}` should reject `{substr}`, got:\n{out}"),
        Err(EmitError::Unsupported { target: t, construct }) => {
            assert_eq!(t, expected_target);
            assert!(
                construct.contains(substr),
                "target `{t}`: expected construct containing `{substr}`, got `{construct}`"
            );
        }
    }
}
