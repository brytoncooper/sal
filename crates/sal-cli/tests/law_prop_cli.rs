//! End-to-end `sal test` property testing of `law` declarations: every worth-authz law passes
//! (exhaustively on small domains), planted bugs shrink to exact minimal SAL counterexamples,
//! `--prop-seed` replays a failure byte for byte, and `.sal-cache/regressions/` replays it first.

mod worth_authz_spec;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static LAW_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct LawTempDir(PathBuf);

impl Drop for LawTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn law_write_sal(tag: &str, src: &str) -> (LawTempDir, PathBuf) {
    let n = LAW_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_law_prop_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    let file = dir.join(format!("{tag}.sal"));
    fs::write(&file, src).expect("write .sal source");
    (LawTempDir(dir), file)
}

fn law_run(flags: &[&str], file: &Path) -> (Output, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).arg("test").args(flags).arg(file).output().expect("run sal test");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    (out, format!("{stdout}{stderr}"))
}

/// The `FAIL law <name> ...` line and its indented detail lines.
fn law_fail_block<'s>(stdout: &'s str, name: &str) -> Vec<&'s str> {
    let head = format!("FAIL law   {name} ");
    let mut lines = stdout.lines().skip_while(|l| !l.starts_with(&head));
    let Some(first) = lines.next() else { return Vec::new() };
    std::iter::once(first).chain(lines.take_while(|l| l.starts_with("    "))).collect()
}

fn law_seed_of(block: &[&str]) -> String {
    let line = block.first().copied().unwrap_or_default();
    let start = line.find("seed 0x").map_or(line.len(), |i| i + "seed ".len());
    line[start..].trim_end_matches(')').to_string()
}

#[test]
fn every_worth_authz_law_passes_or_is_exhausted() {
    let src = worth_authz_spec::authz_source();
    let declared = src.lines().filter(|l| l.starts_with("law ")).count();
    let (_dir, file) = law_write_sal("authz", &src);
    let (out, stdout) = law_run(&["--no-prop-cache"], &file);
    eprintln!("{stdout}");
    assert!(out.status.success(), "{stdout}");
    let exhausted: Vec<&str> = stdout.lines().filter_map(|l| l.strip_prefix("EXHAUSTED law ")).collect();
    let passed: Vec<&str> = stdout.lines().filter_map(|l| l.strip_prefix("PASS law   ")).collect();
    assert_eq!(exhausted.len() + passed.len(), declared, "every law must be checked:\n{stdout}");
    assert!(!stdout.lines().any(|l| l.starts_with("FAIL") || l.starts_with("SKIP")), "{stdout}");
    let names: Vec<&str> = exhausted.iter().map(|l| l.split(' ').next().unwrap_or_default()).collect();
    assert_eq!(names, ["emptyHoldsNone", "disallowedNeverApproves", "unseparatedApproves", "invisibleIsWithheld"]);
    assert!(exhausted.contains(&"disallowedNeverApproves (6 cases, complete domain)"), "{stdout}");
    assert!(exhausted.contains(&"invisibleIsWithheld (8 cases, complete domain)"), "{stdout}");
    assert!(passed.iter().all(|l| l.contains(" (1000 cases, ")), "{stdout}");
    assert!(passed.iter().any(|l| l.starts_with("quorumReached (1000 cases, ") && !l.contains(" 0 discarded")), "{stdout}");
    let summary = format!("laws: 4 exhausted, {} passed, 0 failed, 0 skipped in ", declared - 4);
    assert!(stdout.contains(&summary), "{stdout}");
    assert_eq!(stdout.lines().last(), Some(format!("{declared} passed, 0 failed").as_str()));
}

const BROKEN_SMALL: &str = "law broken(a: UInt16)\n  ensures a < 100\nend\n";

#[test]
fn planted_bug_shrinks_to_minimal_counterexample_and_seed_replays_it() {
    let (dir, file) = law_write_sal("broken", BROKEN_SMALL);
    let (out, stdout) = law_run(&[], &file);
    assert!(!out.status.success(), "a failing law must exit non-zero:\n{stdout}");
    let block = law_fail_block(&stdout, "broken");
    eprintln!("{}", block.join("\n"));
    assert!(block.first().is_some_and(|l| l.starts_with("FAIL law   broken (shrunk in ")), "{stdout}");
    assert_eq!(block.get(1..3), Some(&["    a = 100", "    failure: ensures clause 1 of 1 is false"][..]), "{stdout}");
    let seed = law_seed_of(&block);
    let replay = format!("    replay: sal test --filter broken --prop-seed {seed} {}", file.display());
    assert_eq!(block.get(3), Some(&replay.as_str()), "{stdout}");

    let (_fresh_dir, fresh) = law_write_sal("broken", BROKEN_SMALL);
    let (out, replayed) = law_run(&["--filter", "broken", "--prop-seed", &seed], &fresh);
    assert!(!out.status.success());
    let replayed_block = law_fail_block(&replayed, "broken");
    assert_eq!(replayed_block.first(), block.first(), "--prop-seed must replay the identical failure:\n{replayed}");
    assert_eq!(replayed_block.get(1..3), block.get(1..3));

    let (_, cached) = law_run(&[], &file);
    let cached_block = law_fail_block(&cached, "broken");
    assert!(cached_block.first().is_some_and(|l| l.contains("(replayed from .sal-cache regression, shrunk in 0 steps")), "{cached}");
    assert_eq!(cached_block.get(1), Some(&"    a = 100"));
    assert!(dir.0.join(".sal-cache").join("regressions").is_dir());
}

#[test]
fn planted_worth_authz_slot_bug_shrinks_to_slot_63() {
    let src = worth_authz_spec::authz_source().replace("implies slot < 64", "implies slot < 63");
    let (_dir, file) = law_write_sal("authz_broken", &src);
    let (out, stdout) = law_run(&["--no-prop-cache", "--filter", "customSlotBound", "--prop-cases", "20000"], &file);
    assert!(!out.status.success(), "{stdout}");
    let block = law_fail_block(&stdout, "customSlotBound");
    eprintln!("{}", block.join("\n"));
    assert_eq!(
        block.get(1..4),
        Some(&["    r = Rights(builtin: 0, custom: 9223372036854775808)", "    slot = 63", "    failure: ensures clause 1 of 1 is false"][..]),
        "{stdout}"
    );
    let seed = law_seed_of(&block);
    let (_, replayed) = law_run(&["--no-prop-cache", "--filter", "customSlotBound", "--prop-cases", "20000", "--prop-seed", &seed], &file);
    assert_eq!(law_fail_block(&replayed, "customSlotBound"), block, "seed replay must be identical");
}

const TRAPS_AND_DISCARDS: &str = "\
law overflows(a: UInt8)\n  ensures a + 200 > a\nend\n\n\
law vacuous(a: UInt8)\n  requires a > 255\n  ensures true\nend\n\n\
law textual(s: String)\n  ensures stringLength(s) >= 0\nend\n\n\
law fine(a: Bool, b: Bool)\n  ensures (a and b) == (b and a)\nend\n";

#[test]
fn traps_discards_and_unsupported_parameters_are_reported() {
    let (_dir, file) = law_write_sal("traps", TRAPS_AND_DISCARDS);
    let (out, stdout) = law_run(&["--no-prop-cache"], &file);
    eprintln!("{stdout}");
    assert!(!out.status.success(), "{stdout}");
    let block = law_fail_block(&stdout, "overflows");
    assert_eq!(block.get(1..3), Some(&["    a = 56", "    failure: trapped: integer overflow (trap code 1)"][..]), "{stdout}");
    assert!(stdout.contains("FAIL law   vacuous: too many discarded inputs (256 of 256 rejected by `requires`, none passed)"), "{stdout}");
    assert!(stdout.contains("SKIP law   textual: parameter `s`: `String` values cannot be generated"), "{stdout}");
    assert!(stdout.contains("EXHAUSTED law fine (4 cases, complete domain)"), "{stdout}");
    assert_eq!(stdout.lines().last(), Some("1 passed, 2 failed, 1 skipped"));
}

#[test]
fn prop_flags_are_validated_and_exhaustive_limit_switches_modes() {
    let (_dir, file) = law_write_sal("flags", "law small(a: UInt8)\n  ensures a == a\nend\n");
    let (out, stdout) = law_run(&["--no-prop-cache"], &file);
    assert!(out.status.success() && stdout.contains("EXHAUSTED law small (256 cases, complete domain)"), "{stdout}");
    let (out, stdout) = law_run(&["--no-prop-cache", "--exhaustive-limit", "10", "--prop-cases=50"], &file);
    assert!(out.status.success() && stdout.contains("PASS law   small (50 cases, 0 discarded)"), "{stdout}");
    let (out, stdout) = law_run(&["--prop-seed", "zz"], &file);
    assert!(!out.status.success() && stdout.contains("`--prop-seed` expects an unsigned integer"), "{stdout}");
    let (out, stdout) = law_run(&["--exhaustive-limit=nope"], &file);
    assert!(!out.status.success() && stdout.contains("`--exhaustive-limit` expects an unsigned integer"), "{stdout}");
}

const CHOICE_DECODE: &str = "\
choice C\n  A(x: UInt8)\n  B(y: Int8)\nend\n\n\
choice Tri\n  A(x: Int16, y: UInt8)\n  B\n  C(z: Int64, w: Int64)\nend\n\n\
law decodeTrap(c: C)\n  ensures true\nend\n\n\
law resultDecode(r: Result<UInt8, Int16>)\n  ensures true\nend\n\n\
law tri(t: Tri)\n  ensures true\nend\n";

#[test]
fn choice_payloads_decode_only_inside_their_own_variant() {
    let (_dir, file) = law_write_sal("choice_decode", CHOICE_DECODE);
    let (out, stdout) = law_run(&["--no-prop-cache"], &file);
    eprintln!("{stdout}");
    assert!(out.status.success(), "variant payload words must never be decoded as variant 0:\n{stdout}");
    assert!(stdout.contains("EXHAUSTED law decodeTrap (512 cases, complete domain)"), "{stdout}");
    assert!(stdout.contains("PASS law   resultDecode (1000 cases, 0 discarded)"), "{stdout}");
    assert!(stdout.contains("PASS law   tri (1000 cases, 0 discarded)"), "{stdout}");
}

#[test]
fn int64_min_boundary_is_found_on_every_seed() {
    let (_dir, file) = law_write_sal("min_i64", "law minI64(a: Int64)\n  ensures a >= -9223372036854775807\nend\n");
    for seed in (0..16u64).map(|s| s.to_string()) {
        let (out, stdout) = law_run(&["--no-prop-cache", "--prop-seed", &seed], &file);
        let block = law_fail_block(&stdout, "minI64");
        assert!(!out.status.success(), "seed {seed} missed Int64::MIN:\n{stdout}");
        assert_eq!(block.get(1), Some(&"    a = -9223372036854775808"), "seed {seed}:\n{stdout}");
    }
}

#[test]
fn zero_prop_cases_is_rejected() {
    let (_dir, file) = law_write_sal("zero_cases", "law small(a: UInt8)\n  ensures a == a\nend\n");
    let (out, stdout) = law_run(&["--no-prop-cache", "--exhaustive-limit", "0", "--prop-cases", "0"], &file);
    assert!(!out.status.success(), "0 cases must never report PASS:\n{stdout}");
    assert!(stdout.contains("`--prop-cases` must be at least 1"), "{stdout}");
    assert!(!stdout.contains("PASS law"), "{stdout}");
}

#[test]
fn huge_parameter_word_counts_are_skipped_not_generated() {
    let src = "law huge(xs: Array<Bool, 5000>)\n  ensures true\nend\n\nlaw fine(a: Bool)\n  ensures a == a\nend\n";
    let (_dir, file) = law_write_sal("huge_words", src);
    let (out, stdout) = law_run(&["--no-prop-cache"], &file);
    eprintln!("{stdout}");
    assert!(out.status.success(), "{stdout}");
    assert!(stdout.contains("SKIP law   huge: parameters need 5000 words (at most 4096 can be generated)"), "{stdout}");
    assert!(stdout.contains("EXHAUSTED law fine (2 cases, complete domain)"), "{stdout}");
}

const AUTH_LEVEL: &str = "\
record Auth_Level\n  level: UInt8\nend\n\n\
law levelBound(a: Auth_Level)\n  ensures a.level < 7\nend\n";

#[test]
fn regression_replay_names_the_cache_and_user_underscores_survive() {
    let (_dir, file) = law_write_sal("auth_level", AUTH_LEVEL);
    let (out, first) = law_run(&[], &file);
    assert!(!out.status.success(), "{first}");
    let block = law_fail_block(&first, "levelBound");
    assert_eq!(block.get(1), Some(&"    a = Auth_Level(level: 7)"), "{first}");
    let (_, cached) = law_run(&[], &file);
    let block = law_fail_block(&cached, "levelBound");
    eprintln!("{}", block.join("\n"));
    assert!(block.first().is_some_and(|l| l.contains("replayed from .sal-cache regression")), "{cached}");
    let replay = block.iter().find(|l| l.starts_with("    replay: ")).copied().unwrap_or_default();
    assert!(!replay.contains("--prop-seed"), "a cached failure does not come from the seed: {replay}");
    assert!(replay.contains(".sal-cache") && replay.contains("--no-prop-cache"), "{replay}");
}
