//! Lock-free atomic burn-in counters, 1-second live terminal scoreboard, and JSON/JSONL telemetry.

use serde::Serialize;
use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetCounter {
    C, Rust, Js, Wasm, Swift, Kotlin, WgslNaga, WgslExec, St, StExec,
}

#[derive(Clone, Copy)]
pub enum TelemetrySink<'a> {
    Global,
    Direct(&'a Telemetry),
    None,
}

#[derive(Debug, Clone, Copy, Default)]
struct TargetTotals {
    c_binaries: u64,
    rust_binaries: u64,
    js_runs: u64,
    wasm_runs: u64,
    swift_binaries: u64,
    kotlin_binaries: u64,
    wgsl_naga_validated: u64,
    wgsl_executed: u64,
    st_validated: u64,
    st_executed: u64,
}

struct GlobalTargetCounters {
    c_binaries: AtomicU64,
    rust_binaries: AtomicU64,
    js_runs: AtomicU64,
    wasm_runs: AtomicU64,
    swift_binaries: AtomicU64,
    kotlin_binaries: AtomicU64,
    wgsl_naga_validated: AtomicU64,
    wgsl_executed: AtomicU64,
    st_validated: AtomicU64,
    st_executed: AtomicU64,
}

static GLOBAL_TARGETS: GlobalTargetCounters = GlobalTargetCounters {
    c_binaries: AtomicU64::new(0),
    rust_binaries: AtomicU64::new(0),
    js_runs: AtomicU64::new(0),
    wasm_runs: AtomicU64::new(0),
    swift_binaries: AtomicU64::new(0),
    kotlin_binaries: AtomicU64::new(0),
    wgsl_naga_validated: AtomicU64::new(0),
    wgsl_executed: AtomicU64::new(0),
    st_validated: AtomicU64::new(0),
    st_executed: AtomicU64::new(0),
};

/// Record a real, verified target toolchain execution into the chosen `TelemetrySink`.
pub fn record_target_exec(kind: TargetCounter, count: u64, sink: TelemetrySink<'_>) {
    if count == 0 {
        return;
    }
    match sink {
        TelemetrySink::None => {}
        TelemetrySink::Direct(t) => {
            let slot = match kind {
                TargetCounter::C => &t.c_binaries,
                TargetCounter::Rust => &t.rust_binaries,
                TargetCounter::Js => &t.js_runs,
                TargetCounter::Wasm => &t.wasm_runs,
                TargetCounter::Swift => &t.swift_binaries,
                TargetCounter::Kotlin => &t.kotlin_binaries,
                TargetCounter::WgslNaga => &t.wgsl_naga_validated,
                TargetCounter::WgslExec => &t.wgsl_executed,
                TargetCounter::St => &t.st_validated,
                TargetCounter::StExec => &t.st_executed,
            };
            slot.fetch_add(count, Ordering::Relaxed);
        }
        TelemetrySink::Global => {
            let slot = match kind {
                TargetCounter::C => &GLOBAL_TARGETS.c_binaries,
                TargetCounter::Rust => &GLOBAL_TARGETS.rust_binaries,
                TargetCounter::Js => &GLOBAL_TARGETS.js_runs,
                TargetCounter::Wasm => &GLOBAL_TARGETS.wasm_runs,
                TargetCounter::Swift => &GLOBAL_TARGETS.swift_binaries,
                TargetCounter::Kotlin => &GLOBAL_TARGETS.kotlin_binaries,
                TargetCounter::WgslNaga => &GLOBAL_TARGETS.wgsl_naga_validated,
                TargetCounter::WgslExec => &GLOBAL_TARGETS.wgsl_executed,
                TargetCounter::St => &GLOBAL_TARGETS.st_validated,
                TargetCounter::StExec => &GLOBAL_TARGETS.st_executed,
            };
            slot.fetch_add(count, Ordering::Relaxed);
        }
    }
}

#[derive(Debug, Clone, Copy, Default, Serialize)]
pub struct CounterValues {
    pub diff_programs: u64,
    pub decimal_ops: u64,
    pub aot_binaries: u64,
    pub emit_checks: u64,
    pub c_binaries: u64,
    pub rust_binaries: u64,
    pub js_runs: u64,
    pub wasm_runs: u64,
    pub swift_binaries: u64,
    pub kotlin_binaries: u64,
    pub wgsl_naga_validated: u64,
    pub wgsl_executed: u64,
    pub st_validated: u64,
    pub st_executed: u64,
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
struct StatusFile<'a> {
    elapsed_secs: u64,
    remaining_secs: u64,
    duration_secs: u64,
    finished: bool,
    totals: CounterValues,
    #[serde(skip_serializing_if = "Option::is_none")]
    quality: Option<&'a crate::QualityTotals>,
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
    include_global: bool,
    global_base: TargetTotals,
    pub diff_programs: AtomicU64,
    pub decimal_ops: AtomicU64,
    pub aot_binaries: AtomicU64,
    pub emit_checks: AtomicU64,
    pub c_binaries: AtomicU64,
    pub rust_binaries: AtomicU64,
    pub js_runs: AtomicU64,
    pub wasm_runs: AtomicU64,
    pub swift_binaries: AtomicU64,
    pub kotlin_binaries: AtomicU64,
    pub wgsl_naga_validated: AtomicU64,
    pub wgsl_executed: AtomicU64,
    pub st_validated: AtomicU64,
    pub st_executed: AtomicU64,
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
        let global_base = TargetTotals {
            c_binaries: GLOBAL_TARGETS.c_binaries.load(Ordering::Relaxed),
            rust_binaries: GLOBAL_TARGETS.rust_binaries.load(Ordering::Relaxed),
            js_runs: GLOBAL_TARGETS.js_runs.load(Ordering::Relaxed),
            wasm_runs: GLOBAL_TARGETS.wasm_runs.load(Ordering::Relaxed),
            swift_binaries: GLOBAL_TARGETS.swift_binaries.load(Ordering::Relaxed),
            kotlin_binaries: GLOBAL_TARGETS.kotlin_binaries.load(Ordering::Relaxed),
            wgsl_naga_validated: GLOBAL_TARGETS.wgsl_naga_validated.load(Ordering::Relaxed),
            wgsl_executed: GLOBAL_TARGETS.wgsl_executed.load(Ordering::Relaxed),
            st_validated: GLOBAL_TARGETS.st_validated.load(Ordering::Relaxed),
            st_executed: GLOBAL_TARGETS.st_executed.load(Ordering::Relaxed),
        };
        Ok(Self {
            started: Instant::now(),
            duration_secs,
            out_dir,
            include_global: true,
            global_base,
            diff_programs: AtomicU64::new(0),
            decimal_ops: AtomicU64::new(0),
            aot_binaries: AtomicU64::new(0),
            emit_checks: AtomicU64::new(0),
            c_binaries: AtomicU64::new(0),
            rust_binaries: AtomicU64::new(0),
            js_runs: AtomicU64::new(0),
            wasm_runs: AtomicU64::new(0),
            swift_binaries: AtomicU64::new(0),
            kotlin_binaries: AtomicU64::new(0),
            wgsl_naga_validated: AtomicU64::new(0),
            wgsl_executed: AtomicU64::new(0),
            st_validated: AtomicU64::new(0),
            st_executed: AtomicU64::new(0),
            hostile_inputs: AtomicU64::new(0),
            concurrency_ops: AtomicU64::new(0),
            sace_edits: AtomicU64::new(0),
            unique_bugs: AtomicU64::new(0),
            sace_p50_us: AtomicU64::new(0),
            sace_p99_us: AtomicU64::new(0),
            io_lock: Mutex::new(()),
        })
    }

    /// Create an isolated `Telemetry` instance that ignores process-wide counters (for unit tests).
    pub fn new_isolated(duration_secs: u64, out_dir: PathBuf) -> Result<Self, String> {
        let mut tel = Self::new(duration_secs, out_dir)?;
        tel.include_global = false;
        tel.global_base = TargetTotals::default();
        Ok(tel)
    }

    #[must_use]
    pub fn elapsed(&self) -> Duration {
        self.started.elapsed()
    }

    #[must_use]
    pub fn snapshot(&self) -> CounterValues {
        let g = if self.include_global {
            TargetTotals {
                c_binaries: GLOBAL_TARGETS.c_binaries.load(Ordering::Relaxed),
                rust_binaries: GLOBAL_TARGETS.rust_binaries.load(Ordering::Relaxed),
                js_runs: GLOBAL_TARGETS.js_runs.load(Ordering::Relaxed),
                wasm_runs: GLOBAL_TARGETS.wasm_runs.load(Ordering::Relaxed),
                swift_binaries: GLOBAL_TARGETS.swift_binaries.load(Ordering::Relaxed),
                kotlin_binaries: GLOBAL_TARGETS.kotlin_binaries.load(Ordering::Relaxed),
                wgsl_naga_validated: GLOBAL_TARGETS.wgsl_naga_validated.load(Ordering::Relaxed),
                wgsl_executed: GLOBAL_TARGETS.wgsl_executed.load(Ordering::Relaxed),
                st_validated: GLOBAL_TARGETS.st_validated.load(Ordering::Relaxed),
                st_executed: GLOBAL_TARGETS.st_executed.load(Ordering::Relaxed),
            }
        } else {
            TargetTotals::default()
        };
        let b = self.global_base;
        CounterValues {
            diff_programs: self.diff_programs.load(Ordering::Relaxed),
            decimal_ops: self.decimal_ops.load(Ordering::Relaxed),
            aot_binaries: self.aot_binaries.load(Ordering::Relaxed),
            emit_checks: self.emit_checks.load(Ordering::Relaxed),
            c_binaries: self.c_binaries.load(Ordering::Relaxed) + g.c_binaries.saturating_sub(b.c_binaries),
            rust_binaries: self.rust_binaries.load(Ordering::Relaxed) + g.rust_binaries.saturating_sub(b.rust_binaries),
            js_runs: self.js_runs.load(Ordering::Relaxed) + g.js_runs.saturating_sub(b.js_runs),
            wasm_runs: self.wasm_runs.load(Ordering::Relaxed) + g.wasm_runs.saturating_sub(b.wasm_runs),
            swift_binaries: self.swift_binaries.load(Ordering::Relaxed) + g.swift_binaries.saturating_sub(b.swift_binaries),
            kotlin_binaries: self.kotlin_binaries.load(Ordering::Relaxed) + g.kotlin_binaries.saturating_sub(b.kotlin_binaries),
            wgsl_naga_validated: self.wgsl_naga_validated.load(Ordering::Relaxed) + g.wgsl_naga_validated.saturating_sub(b.wgsl_naga_validated),
            wgsl_executed: self.wgsl_executed.load(Ordering::Relaxed) + g.wgsl_executed.saturating_sub(b.wgsl_executed),
            st_validated: self.st_validated.load(Ordering::Relaxed) + g.st_validated.saturating_sub(b.st_validated),
            st_executed: self.st_executed.load(Ordering::Relaxed) + g.st_executed.saturating_sub(b.st_executed),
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
        let rec = EventRecord { elapsed_ms, kind, detail };
        let Ok(line) = serde_json::to_string(&rec) else {
            return;
        };
        let events_path = self.out_dir.join("events.jsonl");
        if let Ok(mut file) = OpenOptions::new().create(true).append(true).open(events_path) {
            let _ = writeln!(file, "{line}");
        }
    }

    fn write_status_locked(&self, status: &StatusFile<'_>) {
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
        // @sace-calls emit_status
        self.emit_status(prev, dt_ms, finished, None)
    }

    pub(crate) fn emit_quality_summary(&self, totals: &crate::QualityTotals) {
        let elapsed_ms = u64::try_from(self.elapsed().as_millis()).unwrap_or(u64::MAX);
        self.emit_status(CounterValues::default(), elapsed_ms, true, Some(totals));
    }

    fn emit_status(&self, prev: CounterValues, dt_ms: u64, finished: bool, quality: Option<&crate::QualityTotals>) -> CounterValues {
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
            quality,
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
        c_binaries: rate_of(cur.c_binaries.saturating_sub(prev.c_binaries), dt_ms),
        rust_binaries: rate_of(cur.rust_binaries.saturating_sub(prev.rust_binaries), dt_ms),
        js_runs: rate_of(cur.js_runs.saturating_sub(prev.js_runs), dt_ms),
        wasm_runs: rate_of(cur.wasm_runs.saturating_sub(prev.wasm_runs), dt_ms),
        swift_binaries: rate_of(cur.swift_binaries.saturating_sub(prev.swift_binaries), dt_ms),
        kotlin_binaries: rate_of(cur.kotlin_binaries.saturating_sub(prev.kotlin_binaries), dt_ms),
        wgsl_naga_validated: rate_of(cur.wgsl_naga_validated.saturating_sub(prev.wgsl_naga_validated), dt_ms),
        wgsl_executed: rate_of(cur.wgsl_executed.saturating_sub(prev.wgsl_executed), dt_ms),
        st_validated: rate_of(cur.st_validated.saturating_sub(prev.st_validated), dt_ms),
        st_executed: rate_of(cur.st_executed.saturating_sub(prev.st_executed), dt_ms),
        hostile_inputs: rate_of(cur.hostile_inputs.saturating_sub(prev.hostile_inputs), dt_ms),
        concurrency_ops: rate_of(cur.concurrency_ops.saturating_sub(prev.concurrency_ops), dt_ms),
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
        "[{tag} {} rem {}] diff={} ({}/s) dec={} ({}/s) aot={} ({}/s) emit={} ({}/s) targets[c={} rs={} js={} wasm={} swift={} kt={} wgsl={} wgsl_exec={} st={} st_exec={}] hostile={} ({}/s) conc={} ({}/s) sace={} ({}/s p50={}us p99={}us) bugs={}",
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
        totals.c_binaries,
        totals.rust_binaries,
        totals.js_runs,
        totals.wasm_runs,
        totals.swift_binaries,
        totals.kotlin_binaries,
        totals.wgsl_naga_validated,
        totals.wgsl_executed,
        totals.st_validated,
        totals.st_executed,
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
