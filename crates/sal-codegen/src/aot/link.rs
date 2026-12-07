//! Runtime static archive builder (`sal_rt_*`) and linker support for standalone AOT executables.

use super::AotError;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

const TOOL_TIMEOUT: Duration = Duration::from_secs(30);

pub fn run_tool_capture(tool: &OsStr, args: &[&OsStr]) -> Result<Vec<u8>, AotError> {
    let tool_name = tool.to_string_lossy().into_owned();
    let mut child = Command::new(tool)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| AotError::Io(format!("failed to spawn `{tool_name}`: {e}")))?;
    let out_pipe = child.stdout.take();
    let err_pipe = child.stderr.take();
    let out_t = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut r) = out_pipe {
            let _ = r.read_to_end(&mut buf);
        }
        buf
    });
    let err_t = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut r) = err_pipe {
            let _ = r.read_to_end(&mut buf);
        }
        buf
    });
    let deadline = Instant::now() + TOOL_TIMEOUT;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(AotError::ToolFailed {
                    tool: tool_name,
                    status: format!("timed out after {}s", TOOL_TIMEOUT.as_secs()),
                    stderr: String::new(),
                });
            }
            Ok(None) => thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(AotError::Io(format!("wait on `{tool_name}` failed: {e}")));
            }
        }
    };
    let _ = out_t.join();
    let stderr = err_t.join().unwrap_or_default();
    if !status.success() {
        return Err(AotError::ToolFailed {
            tool: tool_name,
            status: status.to_string(),
            stderr: String::from_utf8_lossy(&stderr).trim().to_string(),
        });
    }
    Ok(stderr)
}

fn find_sal_codegen_rlib() -> Result<(PathBuf, PathBuf), AotError> {
    let exe = std::env::current_exe()
        .map_err(|e| AotError::Io(format!("resolve current executable: {e}")))?;
    let Some(exe_dir) = exe.parent() else {
        return Err(AotError::Io(
            "current executable has no parent directory".to_string(),
        ));
    };
    let candidates = [exe_dir.to_path_buf(), exe_dir.join("deps")];
    for dir in candidates {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        let mut best: Option<(std::time::SystemTime, PathBuf)> = None;
        for entry in entries.flatten() {
            let path = entry.path();
            let Some(name) = path.file_name().and_then(OsStr::to_str) else {
                continue;
            };
            let is_match = name == "libsal_codegen.rlib"
                || (name.starts_with("libsal_codegen-") && name.ends_with(".rlib"));
            if !is_match {
                continue;
            }
            let modified = entry
                .metadata()
                .ok()
                .and_then(|m| m.modified().ok())
                .unwrap_or(std::time::UNIX_EPOCH);
            let take = match &best {
                Some((prev, _)) => modified >= *prev,
                None => true,
            };
            if take {
                best = Some((modified, path));
            }
        }
        if let Some((_, rlib)) = best {
            return Ok((dir, rlib));
        }
    }
    Err(AotError::Io(
        "could not locate `libsal_codegen*.rlib` to build AOT runtime staticlib".to_string(),
    ))
}

fn parse_native_static_libs(stderr: &[u8]) -> Vec<String> {
    let text = String::from_utf8_lossy(stderr);
    for line in text.lines() {
        if let Some((_, rest)) = line.split_once("native-static-libs:") {
            let flags: Vec<String> = rest.split_whitespace().map(str::to_string).collect();
            if !flags.is_empty() {
                return flags;
            }
        }
    }
    if cfg!(target_os = "macos") {
        vec!["-liconv".to_string(), "-lm".to_string()]
    } else if cfg!(target_os = "linux") {
        vec!["-lpthread".to_string(), "-ldl".to_string(), "-lm".to_string()]
    } else {
        Vec::new()
    }
}

pub fn object_needs_sal_runtime(obj_path: &Path, c_main: &str) -> Result<bool, AotError> {
    if c_main.contains("sal_rt_") {
        return Ok(true);
    }
    let bytes = fs::read(obj_path)
        .map_err(|e| AotError::Io(format!("read object `{}`: {e}", obj_path.display())))?;
    Ok(bytes.windows(7).any(|w| w == b"sal_rt_"))
}

/// Build a C-linkable static archive exporting all `sal_rt_*` runtime symbols and return
/// the native OS linker flags required when linking it with `cc`.
pub fn build_runtime_staticlib(archive_path: &Path) -> Result<Vec<String>, AotError> {
    let (deps_dir, rlib_path) = find_sal_codegen_rlib()?;
    let mut anchor_name = archive_path
        .file_name()
        .map(OsString::from)
        .unwrap_or_else(|| OsString::from("sal_rt"));
    anchor_name.push(".anchor.rs");
    let anchor_rs = archive_path.with_file_name(anchor_name);
    let anchor_src = "\
extern crate sal_codegen;\n\
#[unsafe(no_mangle)]\n\
pub extern \"C\" fn __sal_rt_link_anchor() -> usize {\n\
    sal_codegen::runtime::runtime_symbols().len()\n\
}\n";
    fs::write(&anchor_rs, anchor_src)
        .map_err(|e| AotError::Io(format!("write runtime anchor `{}`: {e}", anchor_rs.display())))?;

    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| OsString::from("rustc"));
    let mut dep_arg = OsString::from("dependency=");
    dep_arg.push(deps_dir.as_os_str());
    let mut extern_arg = OsString::from("sal_codegen=");
    extern_arg.push(rlib_path.as_os_str());
    let res = run_tool_capture(
        &rustc,
        &[
            OsStr::new("--edition=2024"),
            OsStr::new("--crate-name"),
            OsStr::new("sal_aot_runtime"),
            OsStr::new("--crate-type=staticlib"),
            OsStr::new("--print=native-static-libs"),
            OsStr::new("-L"),
            dep_arg.as_os_str(),
            OsStr::new("--extern"),
            extern_arg.as_os_str(),
            anchor_rs.as_os_str(),
            OsStr::new("-o"),
            archive_path.as_os_str(),
        ],
    );
    let _ = fs::remove_file(&anchor_rs);
    let stderr = res?;
    Ok(parse_native_static_libs(&stderr))
}
