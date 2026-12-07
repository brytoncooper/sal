//! Automatic bug deduplication, SAL source delta-shrinker, and repro artifact writer.

use crate::telemetry::Telemetry;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

const MAX_SHRINK_PROBES: usize = 120;
pub const SHRINK_MAX_TIME: Duration = Duration::from_secs(15);

#[derive(Debug, Clone)]
pub struct BugReport {
    pub index: usize,
    pub pillar: String,
    pub signature: String,
    pub detail: String,
    pub seed: u64,
    pub original_lines: usize,
    pub shrunk_lines: usize,
    pub repro_path: PathBuf,
}

pub struct BugRegistry {
    out_dir: PathBuf,
    telemetry: Arc<Telemetry>,
    bugs: Mutex<BTreeMap<String, BugReport>>,
}

impl BugRegistry {
    #[must_use]
    pub fn new(out_dir: PathBuf, telemetry: Arc<Telemetry>) -> Self {
        Self {
            out_dir,
            telemetry,
            bugs: Mutex::new(BTreeMap::new()),
        }
    }

    #[must_use]
    pub fn bug_count(&self) -> usize {
        self.bugs
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .len()
    }

    pub fn record_bug<F>(
        &self,
        pillar: &str,
        signature: &str,
        detail: &str,
        seed: u64,
        source: &str,
        reproduces: F,
    ) -> bool
    where
        F: Fn(&str) -> bool,
    {
        let dedup_key = format!("{pillar}::{signature}");
        {
            let guard = self.bugs.lock().unwrap_or_else(PoisonError::into_inner);
            if guard.contains_key(&dedup_key) {
                return false;
            }
        }

        let shrunk = if source.is_empty() {
            String::new()
        } else {
            shrink_sal_source(source, &reproduces)
        };

        let mut guard = self.bugs.lock().unwrap_or_else(PoisonError::into_inner);
        if guard.contains_key(&dedup_key) {
            return false;
        }
        let idx = guard.len() + 1;
        let dir_name = format!("{idx:04}_{}", sanitize_slug(pillar));
        let bug_dir = self.out_dir.join("bugs").join(dir_name);
        let repro_path = bug_dir.join("repro.sal");
        let report_path = bug_dir.join("report.txt");

        let _ = fs::create_dir_all(&bug_dir);
        let _ = fs::write(&repro_path, shrunk.as_bytes());
        let report = BugReport {
            index: idx,
            pillar: pillar.to_string(),
            signature: signature.to_string(),
            detail: detail.to_string(),
            seed,
            original_lines: source.lines().count(),
            shrunk_lines: shrunk.lines().count(),
            repro_path: repro_path.clone(),
        };
        let report_text = format_report(&report, source, &shrunk);
        let _ = fs::write(&report_path, report_text.as_bytes());
        guard.insert(dedup_key, report);
        drop(guard);

        self.telemetry
            .alert_new_bug(idx, pillar, signature, &repro_path);
        true
    }

    /// Record a bug and shrink `source` only across candidates whose failure classifier
    /// reproduces the exact `signature` (never collapsing into unrelated errors like `FunctionNotFound`).
    pub fn record_classified_bug<F>(
        &self,
        pillar: &str,
        signature: &str,
        detail: &str,
        seed: u64,
        source: &str,
        classify: F,
    ) -> bool
    where
        F: Fn(&str) -> Option<String>,
    {
        self.record_bug(pillar, signature, detail, seed, source, |cand| {
            classify(cand).as_deref() == Some(signature)
        })
    }

    pub fn record_non_source_bug(
        &self,
        pillar: &str,
        signature: &str,
        detail: &str,
        seed: u64,
        context_snippet: &str,
    ) -> bool {
        self.record_bug(pillar, signature, detail, seed, context_snippet, |_| false)
    }
}

fn sanitize_slug(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '-' {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        "unknown".to_string()
    } else {
        out
    }
}

fn format_report(report: &BugReport, original: &str, shrunk: &str) -> String {
    format!(
        "Bug Index:   #{:04}\nPillar:      {}\nSignature:   {}\nSeed:        0x{:016x}\nLines:       {} to {}\nRepro File:  {}\n\n--- Detail ---\n{}\n\n--- Shrunk Repro ---\n{}\n\n--- Original Input ---\n{}\n",
        report.index,
        report.pillar,
        report.signature,
        report.seed,
        report.original_lines,
        report.shrunk_lines,
        report.repro_path.display(),
        report.detail,
        shrunk,
        original,
    )
}

fn join_lines(lines: &[String]) -> String {
    if lines.is_empty() {
        return String::new();
    }
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

fn delta_delete_lines<F>(
    lines: &mut Vec<String>,
    probes: &mut usize,
    started: Instant,
    max_time: Duration,
    reproduces: &F,
) where
    F: Fn(&str) -> bool,
{
    for chunk in [8usize, 4, 2, 1] {
        if *probes >= MAX_SHRINK_PROBES || started.elapsed() >= max_time {
            break;
        }
        let mut idx = 0usize;
        while idx < lines.len() && *probes < MAX_SHRINK_PROBES && started.elapsed() < max_time {
            let end = (idx + chunk).min(lines.len());
            if end <= idx || lines.len() <= 1 {
                break;
            }
            let mut candidate = Vec::with_capacity(lines.len() - (end - idx));
            candidate.extend_from_slice(&lines[..idx]);
            candidate.extend_from_slice(&lines[end..]);
            let text = join_lines(&candidate);
            *probes += 1;
            if reproduces(&text) {
                *lines = candidate;
            } else {
                idx += 1;
            }
        }
    }
}

fn simplify_statement_line(line: &str) -> Vec<String> {
    let trimmed = line.trim();
    let indent_len = line.len().saturating_sub(line.trim_start().len());
    let pad = &line[..indent_len];
    let mut out = Vec::new();
    if let Some((lhs, rhs)) = trimmed.split_once(" = ") {
        let rhs_trim = rhs.trim();
        for simple in ["0", "1", "true", "false"] {
            if rhs_trim != simple {
                out.push(format!("{pad}{lhs} = {simple}"));
            }
        }
        if let Some(inner) = rhs_trim.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            for op in [" + ", " - ", " * ", " / ", " % ", " and ", " or "] {
                if let Some((left, right)) = inner.split_once(op) {
                    out.push(format!("{pad}{lhs} = {}", left.trim()));
                    out.push(format!("{pad}{lhs} = {}", right.trim()));
                    break;
                }
            }
        }
    } else if let Some(rhs) = trimmed.strip_prefix("return ") {
        let rhs_trim = rhs.trim();
        for simple in ["0", "1", "true", "false"] {
            if rhs_trim != simple {
                out.push(format!("{pad}return {simple}"));
            }
        }
    }
    out
}

fn simplify_statements<F>(
    lines: &mut [String],
    probes: &mut usize,
    started: Instant,
    max_time: Duration,
    reproduces: &F,
) where
    F: Fn(&str) -> bool,
{
    for idx in 0..lines.len() {
        if *probes >= MAX_SHRINK_PROBES || started.elapsed() >= max_time {
            break;
        }
        let alts = simplify_statement_line(&lines[idx]);
        for alt in alts {
            if *probes >= MAX_SHRINK_PROBES || started.elapsed() >= max_time {
                break;
            }
            let saved = std::mem::replace(&mut lines[idx], alt);
            let text = join_lines(lines);
            *probes += 1;
            if reproduces(&text) {
                break;
            }
            lines[idx] = saved;
        }
    }
}

/// Automatically shrink a failing SAL source within a wall-clock deadline while preserving
/// the exact failure predicate, returning the best shrunk reproducer found so far.
pub fn shrink_sal_source_with_budget<F>(source: &str, max_time: Duration, reproduces: &F) -> String
where
    F: Fn(&str) -> bool,
{
    let started = Instant::now();
    if !reproduces(source) {
        return source.to_string();
    }
    let mut lines: Vec<String> = source.lines().map(ToString::to_string).collect();
    if lines.len() <= 1 || started.elapsed() >= max_time {
        return source.to_string();
    }
    let mut probes = 0usize;
    delta_delete_lines(&mut lines, &mut probes, started, max_time, reproduces);
    if started.elapsed() < max_time {
        simplify_statements(&mut lines, &mut probes, started, max_time, reproduces);
    }
    if started.elapsed() < max_time {
        delta_delete_lines(&mut lines, &mut probes, started, max_time, reproduces);
    }
    join_lines(&lines)
}

/// Automatically shrink a failing SAL source while preserving the exact failure predicate.
pub fn shrink_sal_source<F>(source: &str, reproduces: &F) -> String
where
    F: Fn(&str) -> bool,
{
    shrink_sal_source_with_budget(source, SHRINK_MAX_TIME, reproduces)
}

/// Shrink `source` while requiring `classify(candidate)` to match `expected_sig` exactly.
pub fn shrink_matching_signature<F>(source: &str, expected_sig: &str, classify: &F) -> String
where
    F: Fn(&str) -> Option<String>,
{
    shrink_sal_source(source, &|cand| classify(cand).as_deref() == Some(expected_sig))
}
