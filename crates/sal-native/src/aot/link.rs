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

fn find_sal_native_rlib(
    exe_override: Option<&Path>,
    target_dir_override: Option<&Path>,
) -> Result<(Vec<PathBuf>, PathBuf), AotError> {
    let scan_dir = |dir: &Path| -> Option<PathBuf> {
        let mut best: Option<(std::time::SystemTime, PathBuf)> = None;
        for entry in fs::read_dir(dir).ok()?.flatten() {
            let p = entry.path();
            let Some(n) = p.file_name().and_then(OsStr::to_str) else { continue };
            if n != "libsal_native.rlib" && !(n.starts_with("libsal_native-") && n.ends_with(".rlib")) { continue; }
            let mt = entry.metadata().ok().and_then(|m| m.modified().ok()).unwrap_or(std::time::UNIX_EPOCH);
            if best.as_ref().is_none_or(|(prev, _)| mt >= *prev) { best = Some((mt, p)); }
        }
        best.map(|(_, p)| p)
    };
    let owned_exe = if exe_override.is_none() { std::env::current_exe().ok() } else { None };
    let exe_path = exe_override.or(owned_exe.as_deref());
    let owned_target = if target_dir_override.is_none() { std::env::var_os("CARGO_TARGET_DIR").map(PathBuf::from) } else { None };
    let target_dir = target_dir_override.or(owned_target.as_deref());
    let profiles = if cfg!(debug_assertions) { ["debug", "release"] } else { ["release", "debug"] };
    let mut prof_dirs = Vec::new();
    if let Some(exe_dir) = exe_path.and_then(Path::parent) {
        prof_dirs.push(exe_dir.to_path_buf());
        if let Some(parent) = exe_dir.parent() { prof_dirs.push(parent.to_path_buf()); }
    }
    let mut roots = Vec::new();
    if let Some(td) = target_dir { roots.push(td.to_path_buf()); }
    if exe_override.is_none() && target_dir_override.is_none() {
        if let Some(ws) = Path::new(env!("CARGO_MANIFEST_DIR")).parent().and_then(Path::parent) { roots.push(ws.join("target")); }
        if let Ok(cwd) = std::env::current_dir() { roots.push(cwd.join("target")); }
    }
    for root in &roots {
        for prof in profiles { prof_dirs.push(root.join(prof)); }
        for entry in fs::read_dir(root).ok().into_iter().flatten().flatten() {
            let p = entry.path();
            if p.is_dir() {
                for prof in profiles {
                    let cand = p.join(prof);
                    if cand.is_dir() { prof_dirs.push(cand); }
                }
            }
        }
    }
    for dir in &prof_dirs {
        let deps = dir.join("deps");
        if let Some(rlib) = scan_dir(&deps) { return Ok((vec![deps], rlib)); }
        let build_root = dir.join("build");
        let mut best: Option<(std::time::SystemTime, PathBuf)> = None;
        for h in fs::read_dir(build_root.join("sal-native")).ok().into_iter().flatten().flatten() {
            if let Some(rlib) = scan_dir(&h.path().join("out")) {
                let mt = fs::metadata(&rlib).ok().and_then(|m| m.modified().ok()).unwrap_or(std::time::UNIX_EPOCH);
                if best.as_ref().is_none_or(|(prev, _)| mt >= *prev) { best = Some((mt, rlib)); }
            }
        }
        if let Some((_, rlib)) = best {
            let mut dep_dirs = Vec::new();
            if deps.is_dir() { dep_dirs.push(deps); }
            for pkg in fs::read_dir(&build_root).ok().into_iter().flatten().flatten() {
                for h in fs::read_dir(pkg.path()).ok().into_iter().flatten().flatten() {
                    let out = h.path().join("out");
                    if out.is_dir() { dep_dirs.push(out); }
                }
            }
            return Ok((dep_dirs, rlib));
        }
        if let Some(rlib) = scan_dir(dir) {
            let mut dirs = vec![dir.clone()];
            if deps.is_dir() { dirs.push(deps); }
            return Ok((dirs, rlib));
        }
    }
    Err(AotError::Io("could not locate `libsal_native*.rlib` to build AOT runtime staticlib".to_string()))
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
    let (dep_dirs, rlib_path) = find_sal_native_rlib(None, None)?;
    let mut anchor_name = archive_path.file_name().map(OsString::from).unwrap_or_else(|| OsString::from("sal_rt"));
    anchor_name.push(".anchor.rs");
    let anchor_rs = archive_path.with_file_name(anchor_name);
    let anchor_src = "extern crate sal_native;\n#[unsafe(no_mangle)]\npub extern \"C\" fn __sal_rt_link_anchor() -> usize {\n    sal_native::runtime::runtime_symbols().len()\n}\n";
    fs::write(&anchor_rs, anchor_src)
        .map_err(|e| AotError::Io(format!("write runtime anchor `{}`: {e}", anchor_rs.display())))?;
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| OsString::from("rustc"));
    let mut owned_args: Vec<OsString> = vec![
        OsString::from("--edition=2024"), OsString::from("--crate-name"), OsString::from("sal_aot_runtime"),
        OsString::from("--crate-type=staticlib"), OsString::from("--print=native-static-libs"),
    ];
    if let Ok(rf) = std::env::var("RUSTFLAGS") {
        for flag in rf.split_whitespace() {
            if flag.starts_with("-Zsanitizer=") || flag == "-Z" || flag.starts_with("sanitizer=") {
                owned_args.push(OsString::from(flag));
            }
        }
    }
    for d in &dep_dirs {
        owned_args.push(OsString::from("-L"));
        let mut da = OsString::from("dependency=");
        da.push(d.as_os_str());
        owned_args.push(da);
    }
    owned_args.push(OsString::from("--extern"));
    let mut extern_arg = OsString::from("sal_native=");
    extern_arg.push(rlib_path.as_os_str());
    owned_args.push(extern_arg);
    owned_args.push(anchor_rs.as_os_str().to_os_string());
    owned_args.push(OsString::from("-o"));
    owned_args.push(archive_path.as_os_str().to_os_string());
    let arg_refs: Vec<&OsStr> = owned_args.iter().map(OsString::as_os_str).collect();
    let res = run_tool_capture(&rustc, &arg_refs);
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
    fn find_sal_native_rlib_discovers_cargo_target_dir_and_prefers_exe_deps() -> Result<(), String> {
        let base = std::env::temp_dir().join(format!("sal_rlib_lookup_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let rel_deps = base.join("nvme_target/release/deps");
        let exe_bin = base.join("isolated/sal-burnin");
        fs::create_dir_all(&rel_deps).map_err(|e| e.to_string())?;
        fs::create_dir_all(base.join("isolated")).map_err(|e| e.to_string())?;
        let rel_rlib = rel_deps.join("libsal_native-deadbeef.rlib");
        fs::write(&rel_rlib, b"").map_err(|e| e.to_string())?;
        let (dir, rlib) = find_sal_native_rlib(Some(&exe_bin), Some(&base.join("nvme_target")))
            .map_err(|e| e.to_string())?;
        assert_eq!((dir, rlib), (vec![rel_deps], rel_rlib));
        let sib_deps = base.join("isolated/deps");
        fs::create_dir_all(&sib_deps).map_err(|e| e.to_string())?;
        let sib_rlib = sib_deps.join("libsal_native-11111111.rlib");
        fs::write(&sib_rlib, b"").map_err(|e| e.to_string())?;
        let (dir2, rlib2) = find_sal_native_rlib(Some(&exe_bin), Some(&base.join("nvme_target")))
            .map_err(|e| e.to_string())?;
        assert_eq!((dir2, rlib2), (vec![sib_deps], sib_rlib));
        let flat = base.join("flat");
        fs::create_dir_all(flat.join("deps")).map_err(|e| e.to_string())?;
        fs::write(flat.join("libsal_native.rlib"), b"").map_err(|e| e.to_string())?;
        let found = find_sal_native_rlib(Some(&flat.join("sal")), Some(&base.join("none"))).map_err(|e| e.to_string())?;
        assert_eq!(found, (vec![flat.clone(), flat.join("deps")], flat.join("libsal_native.rlib")), "P2-1: keep deps dir");
        let _ = fs::remove_dir_all(&base);
        Ok(())
    }
}
