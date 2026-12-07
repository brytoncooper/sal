//! Lock-free atomic burn-in counters, 1-second live terminal scoreboard, and JSON/JSONL telemetry.

use serde::Serialize;
use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Debug, Clone, Copy, Default, Serialize)]
pub struct CounterValues {
    pub diff_programs: u64,
    pub decimal_ops: u64,
    pub aot_binaries: u64,
    pub emit_checks: u64,
    pub hostile_inputs: u64,
    pub concurrency_ops: u64,
    pub sace_edits: u64,
    pub unique_bugs: u64,
}

#[derive(Debug, Clone, Copy, Default, Serialize)]
pub struct SaceLatencyUs {
    pub p50: u64,
    pub p99: u64,
}

#[derive(Debug, Serialize)]
struct StatusFile {
    elapsed_secs: u64,
    remaining_secs: u64,
    duration_secs: u64,
    finished: bool,
    totals: CounterValues,
    rates_per_sec: CounterValues,
    sace_latency_us: SaceLatencyUs,
}

#[derive(Debug, Serialize)]
struct EventRecord<'a> {
    elapsed_ms: u64,
    kind: &'a str,
    detail: &'a str,
}

pub struct Telemetry {
    started: Instant,
    duration_secs: u64,
    out_dir: PathBuf,
    pub diff_programs: AtomicU64,
    pub decimal_ops: AtomicU64,
    pub aot_binaries: AtomicU64,
    pub emit_checks: AtomicU64,
    pub hostile_inputs: AtomicU64,
    pub concurrency_ops: AtomicU64,
    pub sace_edits: AtomicU64,
    pub unique_bugs: AtomicU64,
    pub sace_p50_us: AtomicU64,
    pub sace_p99_us: AtomicU64,
    io_lock: Mutex<()>,
}

impl Telemetry {
    pub fn new(duration_secs: u64, out_dir: PathBuf) -> Result<Self, String> {
        fs::create_dir_all(&out_dir)
            .map_err(|e| format!("create output dir `{}`: {e}", out_dir.display()))?;
        Ok(Self {
            started: Instant::now(),
            duration_secs,
            out_dir,
            diff_programs: AtomicU64::new(0),
            decimal_ops: AtomicU64::new(0),
            aot_binaries: AtomicU64::new(0),
            emit_checks: AtomicU64::new(0),
            hostile_inputs: AtomicU64::new(0),
            concurrency_ops: AtomicU64::new(0),
            sace_edits: AtomicU64::new(0),
            unique_bugs: AtomicU64::new(0),
            sace_p50_us: AtomicU64::new(0),
            sace_p99_us: AtomicU64::new(0),
            io_lock: Mutex::new(()),
        })
    }

    #[must_use]
    pub fn elapsed(&self) -> Duration {
        self.started.elapsed()
    }

    #[must_use]
    pub fn snapshot(&self) -> CounterValues {
        CounterValues {
            diff_programs: self.diff_programs.load(Ordering::Relaxed),
            decimal_ops: self.decimal_ops.load(Ordering::Relaxed),
            aot_binaries: self.aot_binaries.load(Ordering::Relaxed),
            emit_checks: self.emit_checks.load(Ordering::Relaxed),
            hostile_inputs: self.hostile_inputs.load(Ordering::Relaxed),
            concurrency_ops: self.concurrency_ops.load(Ordering::Relaxed),
            sace_edits: self.sace_edits.load(Ordering::Relaxed),
            unique_bugs: self.unique_bugs.load(Ordering::Relaxed),
        }
    }

    pub fn update_sace_latency(&self, p50_us: u64, p99_us: u64) {
        self.sace_p50_us.store(p50_us, Ordering::Relaxed);
        self.sace_p99_us.store(p99_us, Ordering::Relaxed);
    }

    pub fn log_event(&self, kind: &str, detail: &str) {
        let _guard = self.io_lock.lock().unwrap_or_else(PoisonError::into_inner);
        self.append_event_locked(kind, detail);
    }

    pub fn alert_new_bug(&self, bug_idx: usize, pillar: &str, signature: &str, repro_path: &Path) {
        self.unique_bugs.fetch_add(1, Ordering::Relaxed);
        let _guard = self.io_lock.lock().unwrap_or_else(PoisonError::into_inner);
        let msg = format!(
            "[BUG #{bug_idx:04}][{pillar}] {signature} :: {}",
            repro_path.display()
        );
        eprintln!("{msg}");
        self.append_event_locked("bug", &msg);
    }

    fn append_event_locked(&self, kind: &str, detail: &str) {
        let elapsed_ms = u64::try_from(self.started.elapsed().as_millis()).unwrap_or(u64::MAX);
        let rec = EventRecord {
            elapsed_ms,
            kind,
            detail,
        };
        let Ok(line) = serde_json::to_string(&rec) else {
            return;
        };
        let events_path = self.out_dir.join("events.jsonl");
        if let Ok(mut file) = OpenOptions::new().create(true).append(true).open(events_path) {
            let _ = writeln!(file, "{line}");
        }
    }

    fn write_status_locked(&self, status: &StatusFile) {
        let Ok(json) = serde_json::to_string_pretty(status) else {
            return;
        };
        let tmp_path = self.out_dir.join("status.json.tmp");
        let final_path = self.out_dir.join("status.json");
        if fs::write(&tmp_path, json.as_bytes()).is_ok() {
            let _ = fs::rename(&tmp_path, &final_path);
        }
    }

    pub fn emit_tick(&self, prev: CounterValues, dt_ms: u64, finished: bool) -> CounterValues {
        let cur = self.snapshot();
        let elapsed_secs = self.started.elapsed().as_secs();
        let remaining_secs = self.duration_secs.saturating_sub(elapsed_secs);
        let rates = compute_rates(prev, cur, dt_ms.max(1));
        let lat = SaceLatencyUs {
            p50: self.sace_p50_us.load(Ordering::Relaxed),
            p99: self.sace_p99_us.load(Ordering::Relaxed),
        };
        let status = StatusFile {
            elapsed_secs,
            remaining_secs,
            duration_secs: self.duration_secs,
            finished,
            totals: cur,
            rates_per_sec: rates,
            sace_latency_us: lat,
        };
        let line = format_scoreboard_line(elapsed_secs, remaining_secs, cur, rates, lat, finished);
        let _guard = self.io_lock.lock().unwrap_or_else(PoisonError::into_inner);
        println!("{line}");
        self.write_status_locked(&status);
        self.append_event_locked(if finished { "summary" } else { "tick" }, &line);
        cur
    }
}

fn rate_of(delta: u64, dt_ms: u64) -> u64 {
    delta.saturating_mul(1000) / dt_ms.max(1)
}

fn compute_rates(prev: CounterValues, cur: CounterValues, dt_ms: u64) -> CounterValues {
    CounterValues {
        diff_programs: rate_of(cur.diff_programs.saturating_sub(prev.diff_programs), dt_ms),
        decimal_ops: rate_of(cur.decimal_ops.saturating_sub(prev.decimal_ops), dt_ms),
        aot_binaries: rate_of(cur.aot_binaries.saturating_sub(prev.aot_binaries), dt_ms),
        emit_checks: rate_of(cur.emit_checks.saturating_sub(prev.emit_checks), dt_ms),
        hostile_inputs: rate_of(cur.hostile_inputs.saturating_sub(prev.hostile_inputs), dt_ms),
        concurrency_ops: rate_of(
            cur.concurrency_ops.saturating_sub(prev.concurrency_ops),
            dt_ms,
        ),
        sace_edits: rate_of(cur.sace_edits.saturating_sub(prev.sace_edits), dt_ms),
        unique_bugs: cur.unique_bugs.saturating_sub(prev.unique_bugs),
    }
}

fn fmt_mmss(secs: u64) -> String {
    format!("{:02}:{:02}", secs / 60, secs % 60)
}

fn format_scoreboard_line(
    elapsed_secs: u64,
    remaining_secs: u64,
    totals: CounterValues,
    rates: CounterValues,
    lat: SaceLatencyUs,
    finished: bool,
) -> String {
    let tag = if finished { "FINAL" } else { "LIVE " };
    format!(
        "[{tag} {} rem {}] diff={} ({}/s) dec={} ({}/s) aot={} ({}/s) emit={} ({}/s) hostile={} ({}/s) conc={} ({}/s) sace={} ({}/s p50={}us p99={}us) bugs={}",
        fmt_mmss(elapsed_secs),
        fmt_mmss(remaining_secs),
        totals.diff_programs,
        rates.diff_programs,
        totals.decimal_ops,
        rates.decimal_ops,
        totals.aot_binaries,
        rates.aot_binaries,
        totals.emit_checks,
        rates.emit_checks,
        totals.hostile_inputs,
        rates.hostile_inputs,
        totals.concurrency_ops,
        rates.concurrency_ops,
        totals.sace_edits,
        rates.sace_edits,
        lat.p50,
        lat.p99,
        totals.unique_bugs,
    )
}

pub fn run_reporter(telemetry: Arc<Telemetry>, stop: Arc<AtomicBool>) {
    let mut prev = telemetry.snapshot();
    let mut last_tick = Instant::now();
    while !stop.load(Ordering::Acquire) {
        thread::sleep(Duration::from_millis(100));
        let dt_ms = u64::try_from(last_tick.elapsed().as_millis()).unwrap_or(1000);
        if dt_ms >= 1000 {
            prev = telemetry.emit_tick(prev, dt_ms, false);
            last_tick = Instant::now();
        }
    }
    let final_dt = u64::try_from(last_tick.elapsed().as_millis()).unwrap_or(1000);
    let _ = telemetry.emit_tick(prev, final_dt.max(1), true);
}
