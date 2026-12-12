//! Red-team #3 hardening: facts files are HMAC-signed and verified fail closed (P1-4), proof-cache
//! keys bind the prover build and the Lean prelude (P2-3), and symlinked or group/world-readable
//! cache and key files are refused (P2-4).

use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts};
use sal_mir::fir::{SiteId, lower_module_to_fir};
use sal_prove::cache::hmac::{hmac_load_key_at, hmac_load_or_create_key_at, hmac_sha256};
use sal_prove::cache::{CacheLookup, FsProofCache, ProofCache, ProofKey, lean_prelude_id, owner_keys, owner_keys_in, prover_build_id};
use sal_prove::facts_sig::{sign_facts, verify_signed_facts};
use sal_prove::{ObligationVerdict, TrustLevel};
use std::fmt::Write as _;
use std::path::PathBuf;

const KEY: [u8; 32] = [7; 32];

fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_hygiene_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

fn sample_facts() -> ProvedFacts {
    let mut f = ProvedFacts::default();
    let sites = [(SiteId(0), FactTrust::Certified), (SiteId(2), FactTrust::SmtChecked)].into_iter().collect();
    f.functions.insert("bank::withdraw".into(), FnFacts { fir_hash: [0xab; 32], elide_sites: sites });
    f
}

/// `body` signed with the facts MAC domain (to forge a well-MACed file from another build).
fn mac_with(body: &str, key: &[u8; 32]) -> String {
    let mut msg = b"SAL-FACTS-MAC\0".to_vec();
    msg.extend_from_slice(body.as_bytes());
    hmac_sha256(key, &msg).iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

#[test]
fn signed_facts_verify_and_every_forgery_is_rejected() {
    let facts = sample_facts();
    let text = sign_facts(&facts, &KEY);
    assert_eq!(verify_signed_facts(&text, &KEY), Ok(facts.clone()));
    let (body, _) = text.trim_end().rsplit_once('\n').expect("mac line");
    let old_build = format!("{body}\n").replace(&prover_build_id(), "sal-prove 0.0.0 sal-tier0/0 sal-replay/1 x");
    let mut forgeries = vec![
        ("unsigned", facts.to_text()),
        ("appended site", format!("{text}site 5 certified\n")),
        ("inserted site", text.replace("prover ", "site 5 certified\nprover ")),
        ("trust upgraded", text.replace("site 2 smt", "site 2 certified")),
        ("hash bit", text.replacen("abab", "abaa", 1)),
        ("renamed fn", text.replace("bank::withdraw", "bank::deposit")),
        ("format version", text.replace("sal-proved-facts/1", "sal-proved-facts/2")),
        ("truncated mac", text.replacen("mac ", "mac 0", 1)),
        ("other prover build", format!("{old_build}mac {}\n", mac_with(&old_build, &KEY))),
    ];
    for i in 0..text.len() {
        let mut bytes = text.clone().into_bytes();
        bytes[i] ^= 0x01;
        forgeries.push(("bit flip", String::from_utf8_lossy(&bytes).into_owned()));
    }
    for (tag, forged) in &forgeries {
        assert!(verify_signed_facts(forged, &KEY).is_err(), "{tag}: {forged}");
    }
    assert!(verify_signed_facts(&text, &[8; 32]).is_err(), "signed with another user's key");
    let other = forgeries.iter().find(|(t, _)| *t == "other prover build").map(|(_, f)| verify_signed_facts(f, &KEY));
    assert!(other.is_some_and(|r| r.is_err_and(|e| e.contains("re-run"))), "facts from another prover build are refused");
}

#[test]
fn cache_keys_bind_the_prover_build_and_lean_prelude() {
    let module = sal_core::parse_module("function inc(x: Int32) returns Int32\n  return x + 1\nend\n").expect("parse");
    assert!(sal_core::check_module(&module).is_ok());
    let fir = lower_module_to_fir(&module, None).expect("fir");
    let build = prover_build_id();
    assert!(build.contains(env!("CARGO_PKG_VERSION")) && build.contains("sal-tier0/") && build.contains("sal-replay/") && build.contains("sal-smt-encoder/"), "{build}");
    assert_eq!(owner_keys(&fir, "inc", "tier0"), owner_keys_in(&fir, "inc", "tier0", &build));
    for bumped in [build.replace("sal-tier0/", "sal-tier0/9"), build.replace("sal-replay/", "sal-replay/9"), build.replace(env!("CARGO_PKG_VERSION"), "99.0.0")] {
        assert_ne!(owner_keys_in(&fir, "inc", "tier0", &bumped), owner_keys(&fir, "inc", "tier0"), "{bumped}");
    }
    let (a, b) = (lean_prelude_id("namespace SalRt\n"), lean_prelude_id("namespace SalRt\n-- fixed\n"));
    assert!(a.starts_with("lean-prelude[") && a != b);
    assert_ne!(owner_keys(&fir, "inc", &format!("tier0+{a}")), owner_keys(&fir, "inc", &format!("tier0+{b}")), "a prelude change invalidates every entry");
}

#[cfg(unix)]
#[test]
fn key_files_must_be_private_regular_files() {
    use std::os::unix::fs::PermissionsExt as _;
    let dir = scratch("key");
    let key = dir.join("cache.key");
    let k = hmac_load_or_create_key_at(&key).expect("created");
    assert_eq!(std::fs::metadata(&key).expect("meta").permissions().mode() & 0o777, 0o600, "created owner-only");
    assert_eq!(hmac_load_key_at(&key), Ok(k));
    std::fs::set_permissions(&key, std::fs::Permissions::from_mode(0o644)).expect("chmod");
    assert!(hmac_load_key_at(&key).is_err_and(|e| e.contains("world-accessible")), "a readable key is refused");
    assert!(hmac_load_or_create_key_at(&key).is_err(), "and never silently replaced");
    std::fs::set_permissions(&key, std::fs::Permissions::from_mode(0o600)).expect("chmod");
    let link = dir.join("link.key");
    std::os::unix::fs::symlink(&key, &link).expect("symlink");
    assert!(hmac_load_key_at(&link).is_err_and(|e| e.contains("symlink")));
    assert!(hmac_load_or_create_key_at(&link).is_err_and(|e| e.contains("symlink")));
    assert!(hmac_load_key_at(&dir.join("missing.key")).is_err(), "verification never creates a key");
    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn symlinked_cache_paths_are_refused() {
    let dir = scratch("cache");
    let key = ProofKey([3; 32]);
    let verdicts = vec![("inc#s0".to_string(), ObligationVerdict::Proved(TrustLevel::Tier0))];
    let real = FsProofCache::new(&dir.join("real"), Some(KEY));
    real.store(&key, &verdicts).expect("store");
    assert_eq!(real.load(&key), CacheLookup::Hit(verdicts.clone()));
    std::os::unix::fs::symlink(dir.join("real"), dir.join("linked")).expect("symlink root");
    let linked = FsProofCache::new(&dir.join("linked"), Some(KEY));
    assert!(matches!(linked.load(&key), CacheLookup::Rejected(e) if e.contains("symlink")), "a symlinked cache root is not read");
    assert!(linked.store(&key, &verdicts).is_err(), "nor written through");
    let entry = real.entry_path(&key);
    let moved = dir.join("elsewhere");
    std::fs::rename(&entry, &moved).expect("move entry");
    std::os::unix::fs::symlink(&moved, &entry).expect("symlink entry");
    assert!(matches!(real.load(&key), CacheLookup::Rejected(e) if e.contains("symlink")), "a symlinked entry file is not read");
    assert!(real.store(&key, &verdicts).is_err(), "nor replaced through the link");
    let _ = std::fs::remove_dir_all(&dir);
}
