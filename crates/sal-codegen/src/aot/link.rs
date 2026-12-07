//! Runtime static archive builder (`sal_rt_*`) and linker support for standalone AOT executables.

use super::AotError;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{OnceLock, mpsc};
use std::thread;
use std::time::{Duration, Instant};

const TOOL_TIMEOUT: Duration = Duration::from_secs(30);

static HAS_GNU_TIMEOUT: OnceLock<bool> = OnceLock::new();

fn has_gnu_timeout() -> bool {
    *HAS_GNU_TIMEOUT.get_or_init(|| {
        cfg!(unix)
            && Command::new("timeout")
                .arg("--version")
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .output()
                .is_ok_and(|o| {
                    o.status.success()
                        && String::from_utf8_lossy(&o.stdout).contains("GNU coreutils")
                })
    })
}

fn reap_process_group(pgid: u32) {
    if cfg!(unix) && pgid > 1 {
        let _ = Command::new("sh")
            .args([
                "-c",
                "reap() { for c in $(pgrep -P \"$1\" 2>/dev/null); do reap \"$c\"; done; kill -KILL \"$1\" 2>/dev/null || true; }; reap \"$1\"; kill -KILL -\"$1\" 2>/dev/null || true",
                "_",
                &pgid.to_string(),
            ])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

fn spawn_pipe_reader<R: Read + Send + 'static>(pipe: Option<R>) -> mpsc::Receiver<Vec<u8>> {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut r) = pipe {
            let _ = r.read_to_end(&mut buf);
        }
        let _ = tx.send(buf);
    });
    rx
}

fn drain_pipe(rx: &mpsc::Receiver<Vec<u8>>, deadline: Instant) -> Result<Vec<u8>, ()> {
    match rx.try_recv() {
        Ok(buf) => return Ok(buf),
        Err(mpsc::TryRecvError::Disconnected) => return Ok(Vec::new()),
        Err(mpsc::TryRecvError::Empty) => {}
    }
    let Some(wait) = deadline.checked_duration_since(Instant::now()) else {
        return Err(());
    };
    match rx.recv_timeout(wait) {
        Ok(buf) => Ok(buf),
        Err(mpsc::RecvTimeoutError::Disconnected) => Ok(Vec::new()),
        Err(mpsc::RecvTimeoutError::Timeout) => Err(()),
    }
}

fn run_tool_capture_with_timeout(
    tool: &OsStr,
    args: &[&OsStr],
    timeout: Duration,
) -> Result<Vec<u8>, AotError> {
    let tool_name = tool.to_string_lossy().into_owned();
    let use_timeout = has_gnu_timeout();
    let mut cmd = if use_timeout {
        let mut c = Command::new("timeout");
        c.arg("--kill-after=1")
            .arg("--")
            .arg(format!("{:.3}s", timeout.as_secs_f64().max(0.001)))
            .arg(tool)
            .args(args);
        c
    } else {
        let mut c = Command::new(tool);
        c.args(args);
        c
    };
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| AotError::Io(format!("failed to spawn `{tool_name}`: {e}")))?;
    let pgid = child.id();
    let out_rx = spawn_pipe_reader(child.stdout.take());
    let err_rx = spawn_pipe_reader(child.stderr.take());
    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if Instant::now() >= deadline => {
                reap_process_group(pgid);
                let _ = child.kill();
                let _ = child.wait();
                return Err(AotError::ToolFailed {
                    tool: tool_name,
                    status: format!("timed out after {}ms", timeout.as_millis()),
                    stderr: String::new(),
                });
            }
            Ok(None) => thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                reap_process_group(pgid);
                let _ = child.kill();
                let _ = child.wait();
                return Err(AotError::Io(format!("wait on `{tool_name}` failed: {e}")));
            }
        }
    };
    if use_timeout
        && (status.code() == Some(124)
            || (status.code() == Some(137) && Instant::now() >= deadline))
    {
        reap_process_group(pgid);
        return Err(AotError::ToolFailed {
            tool: tool_name,
            status: format!("timed out after {}ms", timeout.as_millis()),
            stderr: String::new(),
        });
    }
    if drain_pipe(&out_rx, deadline).is_err() {
        reap_process_group(pgid);
        return Err(AotError::ToolFailed {
            tool: tool_name,
            status: format!(
                "timed out after {}ms waiting for stdout EOF",
                timeout.as_millis()
            ),
            stderr: String::new(),
        });
    }
    let Ok(stderr) = drain_pipe(&err_rx, deadline) else {
        reap_process_group(pgid);
        return Err(AotError::ToolFailed {
            tool: tool_name,
            status: format!(
                "timed out after {}ms waiting for stderr EOF",
                timeout.as_millis()
            ),
            stderr: String::new(),
        });
    };
    if use_timeout
        && matches!(status.code(), Some(126 | 127))
        && stderr.starts_with(b"timeout: failed to run command")
    {
        return Err(AotError::Io(format!(
            "failed to spawn `{tool_name}`: {}",
            String::from_utf8_lossy(&stderr).trim()
        )));
    }
    if !status.success() {
        return Err(AotError::ToolFailed {
            tool: tool_name,
            status: status.to_string(),
            stderr: String::from_utf8_lossy(&stderr).trim().to_string(),
        });
    }
    Ok(stderr)
}

pub fn run_tool_capture(tool: &OsStr, args: &[&OsStr]) -> Result<Vec<u8>, AotError> {
    run_tool_capture_with_timeout(tool, args, TOOL_TIMEOUT)
}

fn find_sal_codegen_rlib(
    exe_override: Option<&Path>,
    target_dir_override: Option<&Path>,
) -> Result<(PathBuf, PathBuf), AotError> {
    let owned_exe = if exe_override.is_none() { std::env::current_exe().ok() } else { None };
    let exe_path = exe_override.or(owned_exe.as_deref());
    let owned_target = if target_dir_override.is_none() {
        std::env::var_os("CARGO_TARGET_DIR").map(PathBuf::from)
    } else {
        None
    };
    let target_dir = target_dir_override.or(owned_target.as_deref());

    let mut candidates = Vec::new();
    if let Some(exe_dir) = exe_path.and_then(Path::parent) {
        candidates.push(exe_dir.join("deps"));
        candidates.push(exe_dir.to_path_buf());
        if let Some(parent) = exe_dir.parent() {
            candidates.push(parent.join("deps"));
        }
    }
    let profiles = if cfg!(debug_assertions) { ["debug", "release"] } else { ["release", "debug"] };
    if let Some(td) = target_dir {
        for prof in profiles {
            candidates.push(td.join(prof).join("deps"));
        }
    }
    if exe_override.is_none() && target_dir_override.is_none() {
        if let Some(ws) = Path::new(env!("CARGO_MANIFEST_DIR")).parent().and_then(Path::parent) {
            for prof in profiles {
                candidates.push(ws.join("target").join(prof).join("deps"));
            }
        }
        if let Ok(cwd) = std::env::current_dir() {
            for prof in profiles {
                candidates.push(cwd.join("target").join(prof).join("deps"));
            }
        }
    }
    for dir in candidates {
        let Ok(entries) = fs::read_dir(&dir) else { continue };
        let mut best: Option<(std::time::SystemTime, PathBuf)> = None;
        for entry in entries.flatten() {
            let path = entry.path();
            let Some(name) = path.file_name().and_then(OsStr::to_str) else { continue };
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
            if best.as_ref().is_none_or(|(prev, _)| modified >= *prev) {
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
    let (deps_dir, rlib_path) = find_sal_codegen_rlib(None, None)?;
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

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    fn pid_is_alive(pid: &str) -> bool {
        Command::new("sh")
            .args(["-c", "kill -0 \"$1\" 2>/dev/null", "_", pid])
            .status()
            .is_ok_and(|s| s.success())
    }

    #[test]
    fn run_tool_capture_times_out_on_pipe_holding_grandchild_and_reaps() -> Result<(), String> {
        let pid_file = std::env::temp_dir().join(format!(
            "sal_link_grandchild_{}.pid",
            std::process::id()
        ));
        let _ = fs::remove_file(&pid_file);
        let start = Instant::now();
        let res = run_tool_capture_with_timeout(
            OsStr::new("sh"),
            &[
                OsStr::new("-c"),
                OsStr::new("sleep 30 & echo $! > \"$1\"; echo done"),
                OsStr::new("_"),
                pid_file.as_os_str(),
            ],
            Duration::from_millis(180),
        );
        let elapsed = start.elapsed();
        let pid_str = fs::read_to_string(&pid_file)
            .map_err(|e| format!("read pid file: {e}"))?
            .trim()
            .to_string();
        let _ = fs::remove_file(&pid_file);
        assert!(elapsed < Duration::from_secs(2), "exceeded deadline: {elapsed:?}");
        match res {
            Err(AotError::ToolFailed { status, .. }) => {
                assert!(status.contains("timed out"), "expected timeout, got {status}");
            }
            other => return Err(format!("expected ToolFailed timeout, got {other:?}")),
        }
        if has_gnu_timeout() {
            thread::sleep(Duration::from_millis(50));
            assert!(!pid_is_alive(&pid_str), "grandchild {pid_str} still alive");
        }
        Ok(())
    }

    #[test]
    fn run_tool_capture_reaps_descendants_on_timeout() -> Result<(), String> {
        let pid_file = std::env::temp_dir().join(format!(
            "sal_link_descendant_{}.pid",
            std::process::id()
        ));
        let _ = fs::remove_file(&pid_file);
        let start = Instant::now();
        let res = run_tool_capture_with_timeout(
            OsStr::new("sh"),
            &[
                OsStr::new("-c"),
                OsStr::new("sleep 30 & echo $! > \"$1\"; wait"),
                OsStr::new("_"),
                pid_file.as_os_str(),
            ],
            Duration::from_millis(180),
        );
        let elapsed = start.elapsed();
        let pid_str = fs::read_to_string(&pid_file)
            .map_err(|e| format!("read pid file: {e}"))?
            .trim()
            .to_string();
        let _ = fs::remove_file(&pid_file);
        assert!(elapsed < Duration::from_secs(2), "exceeded deadline: {elapsed:?}");
        match res {
            Err(AotError::ToolFailed { status, .. }) => {
                assert!(status.contains("timed out"), "expected timeout, got {status}");
            }
            other => return Err(format!("expected ToolFailed timeout, got {other:?}")),
        }
        if has_gnu_timeout() {
            thread::sleep(Duration::from_millis(50));
            assert!(!pid_is_alive(&pid_str), "descendant {pid_str} still alive");
        }
        Ok(())
    }

    #[test]
    fn find_sal_codegen_rlib_discovers_cargo_target_dir_and_prefers_exe_deps() -> Result<(), String> {
        let base = std::env::temp_dir().join(format!("sal_rlib_lookup_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let rel_deps = base.join("nvme_target/release/deps");
        let exe_bin = base.join("isolated/sal-burnin");
        fs::create_dir_all(&rel_deps).map_err(|e| e.to_string())?;
        fs::create_dir_all(base.join("isolated")).map_err(|e| e.to_string())?;
        let rel_rlib = rel_deps.join("libsal_codegen-deadbeef.rlib");
        fs::write(&rel_rlib, b"").map_err(|e| e.to_string())?;
        let (dir, rlib) = find_sal_codegen_rlib(Some(&exe_bin), Some(&base.join("nvme_target")))
            .map_err(|e| e.to_string())?;
        assert_eq!((dir, rlib), (rel_deps, rel_rlib));
        let sib_deps = base.join("isolated/deps");
        fs::create_dir_all(&sib_deps).map_err(|e| e.to_string())?;
        let sib_rlib = sib_deps.join("libsal_codegen-11111111.rlib");
        fs::write(&sib_rlib, b"").map_err(|e| e.to_string())?;
        let (dir2, rlib2) = find_sal_codegen_rlib(Some(&exe_bin), Some(&base.join("nvme_target")))
            .map_err(|e| e.to_string())?;
        assert_eq!((dir2, rlib2), (sib_deps, sib_rlib));
        let _ = fs::remove_dir_all(&base);
        Ok(())
    }
}
