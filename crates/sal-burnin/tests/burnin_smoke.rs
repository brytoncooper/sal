use sal_burnin::diff::{JitCallOutcome, classify_jit_i64_divergence, eval_jit_i64_outcome};
use sal_burnin::diff_emit::{EmitCheckKind, verify_scalar_edit_emit_targets};
use sal_burnin::diff_exec::{run_cmd_with_timeout, wait_with_timeout};
use sal_burnin::diff_wave1::{
    classify_aot_i64_failure, classify_aot_rt_i64_failure, classify_live_emit_failure,
    classify_live_jit_i64_failure, classify_live_wasm_i64_failure, classify_wasm_rt_i64_failure,
    has_int_entry,
};
use sal_burnin::gen_wave1::generate_scalar_edit_case;
use sal_burnin::rng::Rng;
use sal_burnin::shrink::shrink_matching_signature;
use sal_core::{check_module, parse_module};
use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static SMOKE_SEQ: AtomicU64 = AtomicU64::new(0);

struct SmokeDir(PathBuf);

impl Drop for SmokeDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn make_smoke_dir(tag: &str) -> SmokeDir {
    let seq = SMOKE_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "sal_burnin_smoke_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create smoke temp dir");
    SmokeDir(dir)
}

#[test]
fn shrinker_preserves_exact_value_mismatch_signature() {
    let original = "\
function unusedOne(a: Int) returns Int
  effects none
do
  return a + 10
end

function unusedTwo(b: Int) returns Int
  effects none
do
  return b * 2
end

function entry() returns Int
  effects none
do
  let x: Int = 40
  let y: Int = 1
  return x + y
end
";
    assert_eq!(
        classify_jit_i64_divergence(original, Some(42)).as_deref(),
        Some("jit_value_mismatch")
    );
    let no_entry = "\
function helper() returns Int
  effects none
do
  return 1
end
";
    assert_eq!(
        classify_jit_i64_divergence(no_entry, Some(42)).as_deref(),
        Some("jit_function_not_found")
    );

    let shrunk = shrink_matching_signature(original, "jit_value_mismatch", &|cand| {
        classify_jit_i64_divergence(cand, Some(42))
    });
    assert!(
        shrunk.lines().count() < original.lines().count(),
        "expected shrinker to remove unused lines:\n{shrunk}"
    );
    assert!(
        shrunk.contains("function entry()"),
        "shrinker must NEVER drop entry() into FunctionNotFound:\n{shrunk}"
    );
    assert_eq!(
        classify_jit_i64_divergence(&shrunk, Some(42)).as_deref(),
        Some("jit_value_mismatch"),
        "shrunk program changed failure signature:\n{shrunk}"
    );
    match eval_jit_i64_outcome(&shrunk) {
        Ok(JitCallOutcome::Value(v)) => {
            assert_ne!(v, 42, "shrunk program must still mismatch expected 42:\n{shrunk}");
        }
        other => panic!("expected Value mismatch after shrinking, got {other:?}:\n{shrunk}"),
    }
}

#[test]
fn wait_with_timeout_kills_hung_child() {
    let child = Command::new("sh")
        .args(["-c", "exec sleep 10"])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn sh sleep");
    let start = Instant::now();
    let res = wait_with_timeout(child, Duration::from_millis(120), "hung_test");
    assert!(
        start.elapsed() < Duration::from_secs(3),
        "wait_with_timeout took too long: {:?}",
        start.elapsed()
    );
    let err = res.expect_err("expected timeout error");
    assert!(err.contains("timed out"), "unexpected timeout error: {err}");
}

#[test]
fn scalar_edit_emit_c_rust_swift_parity() {
    let mut rng = Rng::new(0x5a1_ed17);
    for idx in 0..3 {
        let seed = rng.next_u64();
        let scase = generate_scalar_edit_case(&mut rng, seed);
        let module = parse_module(&scase.source).expect("parse scalar edit case");
        check_module(&module).expect("check scalar edit case");
        let count = verify_scalar_edit_emit_targets(&module, scase.expected, true, &format!("se_{idx}"))
            .expect("C11/Rust/Swift scalar edit emit + exec parity");
        assert_eq!(count, 6);
    }
}

#[test]
fn burnin_all_modes_smoke_one_second() {
    let bin = env!("CARGO_BIN_EXE_sal-burnin");
    let tmp = make_smoke_dir("all");
    let output = Command::new(bin)
        .args([
            "--mode",
            "all",
            "--duration",
            "1",
            "--threads",
            "4",
            "--sace-symbols",
            "150",
            "--seed",
            "0x5a1",
            "--out",
        ])
        .arg(&tmp.0)
        .output()
        .expect("run sal-burnin --mode all");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "sal-burnin failed ({}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        output.status
    );

    let status_text = fs::read_to_string(tmp.0.join("status.json")).expect("read status.json");
    let status: Value = serde_json::from_str(&status_text).expect("parse status.json");
    assert_eq!(status["finished"], Value::Bool(true), "status: {status_text}");
    assert_eq!(status["totals"]["unique_bugs"], Value::from(0), "status: {status_text}");
    assert!(
        status["totals"]["diff_programs"].as_u64().unwrap_or(0) > 0,
        "expected diff_programs > 0: {status_text}"
    );
    assert!(
        status["totals"]["decimal_ops"].as_u64().unwrap_or(0) > 0,
        "expected decimal_ops > 0: {status_text}"
    );
    assert!(
        status["totals"]["emit_checks"].as_u64().unwrap_or(0) > 0,
        "expected emit_checks > 0: {status_text}"
    );
    assert!(
        status["totals"]["hostile_inputs"].as_u64().unwrap_or(0) > 0,
        "expected hostile_inputs > 0: {status_text}"
    );
    assert!(
        status["totals"]["concurrency_ops"].as_u64().unwrap_or(0) > 0,
        "expected concurrency_ops > 0: {status_text}"
    );
    assert!(
        status["totals"]["sace_edits"].as_u64().unwrap_or(0) > 0,
        "expected sace_edits > 0: {status_text}"
    );

    let events_text = fs::read_to_string(tmp.0.join("events.jsonl")).expect("read events.jsonl");
    let events: Vec<Value> = events_text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSONL event"))
        .collect();
    assert!(
        events.iter().any(|e| e["kind"] == "start")
            && events.iter().any(|e| e["kind"] == "summary")
            && events.iter().any(|e| e["kind"] == "done"),
        "expected start, summary, and done events in {events_text}"
    );
}

#[test]
fn burnin_help_and_aot_mode_smoke() {
    let bin = env!("CARGO_BIN_EXE_sal-burnin");
    let help = Command::new(bin)
        .arg("--help")
        .output()
        .expect("run sal-burnin --help");
    assert!(help.status.success());
    let help_text = String::from_utf8_lossy(&help.stdout);
    for flag in ["--duration", "--threads", "--mode", "--out", "--seed", "--sace-symbols", "--no-aot"] {
        assert!(help_text.contains(flag), "missing {flag} in --help:\n{help_text}");
    }

    for (mode, seed, counter) in [
        ("aot", "0x5a2", "aot_binaries"),
        ("emit", "0x5a3", "emit_checks"),
        ("diff", "0x5a4", "aot_binaries"),
    ] {
        let tmp = make_smoke_dir(mode);
        let out = Command::new(bin)
            .args(["--mode", mode, "--duration", "1", "--threads", "1", "--seed", seed, "--out"])
            .arg(&tmp.0)
            .output()
            .expect("run sal-burnin mode");
        assert!(
            out.status.success(),
            "{mode} smoke failed:\nstdout:{}\nstderr:{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let status_text = fs::read_to_string(tmp.0.join("status.json")).expect("read status.json");
        let status: Value = serde_json::from_str(&status_text).expect("parse status.json");
        assert_eq!(status["totals"]["unique_bugs"], Value::from(0), "{mode} status: {status_text}");
        assert!(
            status["totals"][counter].as_u64().unwrap_or(0) >= 1,
            "{mode} expected {counter} >= 1: {status_text}"
        );
    }
}

#[test]
fn emit_shrinker_distinguishes_value_mismatch_from_missing_entry() {
    let src = "function helper() returns Int\ndo\n  return 1\nend\nfunction entry() returns Int\ndo\n  return 42\nend\n";
    let mismatch_sig = sal_burnin::diff_emit::classify_emit_failure(
        src,
        43,
        true,
        sal_burnin::diff_emit::EmitCheckKind::AllTargets,
    );
    assert_eq!(mismatch_sig.as_deref(), Some("emit_c_value_mismatch"));
    let no_entry = "function helper() returns Int\ndo\n  return 1\nend\n";
    let compile_sig = sal_burnin::diff_emit::classify_emit_failure(
        no_entry,
        43,
        true,
        sal_burnin::diff_emit::EmitCheckKind::AllTargets,
    );
    assert_eq!(compile_sig, None);
    assert_ne!(mismatch_sig, compile_sig);
}

#[cfg(unix)]
#[test]
fn run_cmd_with_timeout_reaps_pipe_holding_grandchild() {
    let tmp = make_smoke_dir("grandchild");
    let pid_file = tmp.0.join("grandchild.pid");
    let mut cmd = Command::new("sh");
    cmd.args(["-c", "sleep 30 & echo $! > \"$1\"; echo early_exit", "_"])
        .arg(&pid_file);
    let start = Instant::now();
    let res = run_cmd_with_timeout(&mut cmd, None, Duration::from_millis(200), "grandchild_pipe");
    let elapsed = start.elapsed();
    assert!(elapsed < Duration::from_secs(2), "pipe-holding grandchild stalled past timeout: {elapsed:?}");
    let err = res.expect_err("expected timeout error when grandchild holds stdout open");
    assert!(err.contains("timed out"), "unexpected error: {err}");

    let pid_str = fs::read_to_string(&pid_file).expect("read grandchild pid").trim().to_string();
    assert!(!pid_str.is_empty(), "empty grandchild pid");
    let has_gnu_timeout = Command::new("timeout")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success() && String::from_utf8_lossy(&o.stdout).contains("GNU coreutils"));
    if has_gnu_timeout {
        std::thread::sleep(Duration::from_millis(50));
        let alive = Command::new("sh")
            .args(["-c", "kill -0 \"$1\" 2>/dev/null", "_", &pid_str])
            .status()
            .is_ok_and(|s| s.success());
        assert!(!alive, "grandchild pid {pid_str} was not reaped after timeout");
    }
}

#[cfg(unix)]
#[test]
fn run_cmd_with_timeout_does_not_stall_on_blocked_stdin() {
    let mut cmd = Command::new("sh");
    cmd.args(["-c", "exec sleep 10"]);
    let big_stdin = vec![b'x'; 512 * 1024];
    let start = Instant::now();
    let res = run_cmd_with_timeout(&mut cmd, Some(&big_stdin), Duration::from_millis(180), "blocked_stdin");
    let elapsed = start.elapsed();
    assert!(elapsed < Duration::from_secs(2), "blocked stdin stalled past timeout: {elapsed:?}");
    let err = res.expect_err("expected timeout error on child ignoring stdin");
    assert!(err.contains("timed out"), "unexpected error: {err}");
}

#[test]
fn live_shrinker_rejects_valid_candidate_and_missing_entry() {
    let valid_eight = "\
function entry() returns Int
  effects none
do
  return 8
end
";
    let unit_entry = "\
unit Meters: Int
function entry() returns Meters
  effects none
do
  return 8 Meters
end
";
    let no_entry = "\
function helper() returns Int
  effects none
do
  return 1
end
";
    let bad_sig_entry = "\
function entry(x: Int) returns Int
  effects none
do
  return x
end
";
    assert!(has_int_entry(valid_eight));
    assert!(has_int_entry(unit_entry));
    assert!(!has_int_entry(no_entry));
    assert!(!has_int_entry(bad_sig_entry));

    assert_eq!(classify_live_jit_i64_failure(valid_eight, false), None);
    assert_eq!(classify_live_wasm_i64_failure(valid_eight, false, "wasm_value_mismatch"), None);
    assert_eq!(classify_wasm_rt_i64_failure(valid_eight, 7), None);
    assert_eq!(classify_aot_i64_failure(valid_eight, 7, "smoke_aot_valid"), None);
    assert_eq!(classify_live_emit_failure(valid_eight, true, EmitCheckKind::AllTargets), None);
    assert_ne!(
        classify_live_emit_failure(valid_eight, true, EmitCheckKind::HostTargets).as_deref(),
        Some("emit_c_value_mismatch")
    );
    let mut rng = Rng::new(0x5a1_ed99);
    let se_seed = rng.next_u64();
    let scase = generate_scalar_edit_case(&mut rng, se_seed);
    assert_eq!(
        classify_live_emit_failure(&scase.source, true, EmitCheckKind::ScalarEditTargets),
        None
    );

    assert_eq!(classify_live_jit_i64_failure(no_entry, false), None);
    assert_eq!(classify_live_wasm_i64_failure(no_entry, false, "wasm_compile"), None);
    assert_eq!(classify_wasm_rt_i64_failure(no_entry, 7), None);
    assert_eq!(classify_aot_i64_failure(no_entry, 7, "smoke_aot_noentry"), None);
    assert_eq!(classify_aot_rt_i64_failure(no_entry, 7, "smoke_aot_rt_noentry"), None);
    assert_eq!(classify_live_emit_failure(no_entry, true, EmitCheckKind::HostTargets), None);
    assert_eq!(classify_live_emit_failure(no_entry, true, EmitCheckKind::ScalarEditTargets), None);
}
