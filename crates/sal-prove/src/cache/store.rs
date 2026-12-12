//! The on-disk proof cache: one authenticated text entry per key at
//! `<root>/proofs/v1/<aa>/<bb..>` (hex key), replaced atomically (temp file + rename). A
//! symlink anywhere from `<root>` down to the entry is refused for reads and writes, so a
//! planted link can neither feed entries in nor redirect writes elsewhere.
//!
//! ```text
//! sal-proof-entry/1
//! key <hex key>
//! ob <obligation id> proved <trust>
//! ob <obligation id> refuted <escaped counterexample>
//! mac <hex HMAC-SHA256 of everything above>
//! ```

use super::hmac::{hmac_eq, hmac_sha256};
use super::key::ProofKey;
use super::{CacheLookup, ProofCache};
use crate::obligation::{ObligationVerdict, TrustLevel};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// First line of every entry.
const STORE_HEADER: &str = "sal-proof-entry/1";

/// Domain separator of entry MACs.
const STORE_MAC_DOMAIN: &[u8] = b"SAL-PROOF-MAC\0";

/// Distinguishes temp files of concurrent writers in one process.
static STORE_TMP: AtomicU64 = AtomicU64::new(0);

/// `\`, newline and carriage return escaped (entries are line-based).
fn store_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('\n', "\\n").replace('\r', "\\r")
}

fn store_unescape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut it = s.chars();
    while let Some(c) = it.next() {
        match (c, c == '\\') {
            (_, true) => match it.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some(o) => out.push(o),
                None => {}
            },
            (c, false) => out.push(c),
        }
    }
    out
}

fn store_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// The proof cache under a directory (normally `.sal-cache` next to the source file).
#[derive(Debug, Clone)]
pub struct FsProofCache {
    root: PathBuf,
    mac_key: Option<[u8; 32]>,
}

/// Refuses `path` when it or any directory from `root` down to it is a symlink (a missing
/// component is fine: nothing to follow).
fn store_no_symlinks(root: &Path, path: &Path) -> Result<(), String> {
    let mut at = root.to_path_buf();
    let rest = path.strip_prefix(root).map_err(|_| format!("{} is outside the cache", path.display()))?;
    for part in std::iter::once(None).chain(rest.components().map(Some)) {
        if let Some(c) = part {
            at.push(c);
        }
        if std::fs::symlink_metadata(&at).is_ok_and(|m| m.file_type().is_symlink()) {
            return Err(format!("{} is a symlink (refused)", at.display()));
        }
    }
    Ok(())
}

// @sace-calls store_unescape
/// Parses one `ob` line.
fn store_parse_ob(line: &str) -> Option<(String, ObligationVerdict)> {
    let mut parts = line.splitn(4, ' ');
    let (Some("ob"), Some(id), Some(kind)) = (parts.next(), parts.next(), parts.next()) else { return None };
    let rest = parts.next().unwrap_or("");
    let v = match kind {
        "proved" => ObligationVerdict::Proved(TrustLevel::parse(rest)?),
        "refuted" => ObligationVerdict::Refuted { counterexample: store_unescape(rest), replay_verified: true },
        _ => return None,
    };
    Some((id.to_string(), v))
}

impl FsProofCache {
    /// A cache rooted at `root`; entries are authenticated with `mac_key` (`None`: entries are
    /// written unauthenticated and never trusted).
    #[must_use]
    pub fn new(root: &Path, mac_key: Option<[u8; 32]>) -> Self {
        Self { root: root.to_path_buf(), mac_key }
    }

    // @sace-calls hex
    /// The entry file of `key`.
    #[must_use]
    pub fn entry_path(&self, key: &ProofKey) -> PathBuf {
        let hex = key.hex();
        let (a, b) = hex.split_at(2);
        self.root.join("proofs").join("v1").join(a).join(b)
    }

    fn mac(&self, body: &str) -> Option<String> {
        let k = self.mac_key?;
        let mut msg = STORE_MAC_DOMAIN.to_vec();
        msg.extend_from_slice(body.as_bytes());
        Some(store_hex(&hmac_sha256(&k, &msg)))
    }
}

impl ProofCache for FsProofCache {
    // @sace-calls hex
    // @sace-calls entry_path
    // @sace-calls mac
    // @sace-calls store_parse_ob
    // @sace-calls hmac_eq
    // @sace-calls store_no_symlinks
    fn load(&self, key: &ProofKey) -> CacheLookup {
        let path = self.entry_path(key);
        if let Err(e) = store_no_symlinks(&self.root, &path) {
            return CacheLookup::Rejected(e);
        }
        let Ok(text) = std::fs::read_to_string(&path) else { return CacheLookup::Miss };
        let Some((body, mac_line)) = text.trim_end_matches('\n').rsplit_once('\n') else { return CacheLookup::Rejected("truncated entry".into()) };
        let body = format!("{body}\n");
        let Some(mac) = mac_line.strip_prefix("mac ") else { return CacheLookup::Rejected("unauthenticated entry (no MAC)".into()) };
        let Some(expected) = self.mac(&body) else { return CacheLookup::Rejected("no cache key to authenticate the entry".into()) };
        if !hmac_eq(mac.as_bytes(), expected.as_bytes()) {
            return CacheLookup::Rejected("MAC mismatch (tampered or foreign entry)".into());
        }
        let mut lines = body.lines();
        if lines.next() != Some(STORE_HEADER) || lines.next() != Some(format!("key {}", key.hex()).as_str()) {
            return CacheLookup::Rejected("entry is for another key or schema".into());
        }
        match lines.map(store_parse_ob).collect::<Option<Vec<_>>>() {
            Some(v) => CacheLookup::Hit(v),
            None => CacheLookup::Rejected("malformed entry".into()),
        }
    }

    // @sace-calls hex
    // @sace-calls entry_path
    // @sace-calls mac
    // @sace-calls store_escape
    // @sace-calls store_no_symlinks
    fn store(&self, key: &ProofKey, verdicts: &[(String, ObligationVerdict)]) -> Result<(), String> {
        let mut body = format!("{STORE_HEADER}\nkey {}\n", key.hex());
        for (id, v) in verdicts {
            match v {
                ObligationVerdict::Proved(t) => writeln!(body, "ob {id} proved {}", t.as_str()),
                ObligationVerdict::Refuted { counterexample, replay_verified: true } => writeln!(body, "ob {id} refuted {}", store_escape(counterexample)),
                _ => continue,
            }
            .map_err(|e| e.to_string())?;
        }
        let text = match self.mac(&body) {
            Some(m) => format!("{body}mac {m}\n"),
            None => body,
        };
        let path = self.entry_path(key);
        let dir = path.parent().ok_or("cache path has no parent")?;
        store_no_symlinks(&self.root, &path)?;
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        store_no_symlinks(&self.root, &path)?;
        let n = STORE_TMP.fetch_add(1, Ordering::Relaxed);
        let tmp = dir.join(format!(".tmp{}-{n}", std::process::id()));
        std::fs::write(&tmp, text).and_then(|()| std::fs::rename(&tmp, &path)).map_err(|e| {
            let _ = std::fs::remove_file(&tmp);
            format!("{}: {e}", path.display())
        })
    }
}
