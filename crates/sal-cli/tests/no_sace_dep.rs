//! Hard architectural guard: the SAL compiler and verification stack never depends on SACE.
//!
//! Every workspace crate except the SACE adapter (`sal-sace`) and the burn-in harness that
//! drives it (`sal-burnin`) must build standalone on plain `.sal` files: none of its
//! `[dependencies]` / `[build-dependencies]` (including `[target.*]` tables and `package =`
//! renames), followed transitively through workspace path dependencies, may be `sal-sace`, a
//! `sace-*` crate, or the SACE git repository. Direct `[dev-dependencies]` are held to the same
//! rule, and transitive dev paths only through the explicitly listed legacy edges below.
//!
//! The manifests are parsed with a small line-based reader (no TOML dependency), which covers
//! every form this workspace uses: `name = "ver"`, `name = { .. }`, `name.workspace = true`
//! and `[dependencies.name]` tables.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Crates that must stay SACE-free (new crates are guarded automatically).
const REQUIRED_GUARDED: &[&str] = &["sal-core", "sal-mir", "sal-prop", "sal-prove", "sal-emit", "sal-native", "sal-codegen", "sal-cli"];

/// The only workspace crates allowed to depend on SACE.
const SACE_ADAPTERS: &[&str] = &["sal-sace", "sal-burnin"];

/// Legacy dev-only edges into an adapter: `sal-codegen`'s parity tests reuse `sal-burnin`
/// oracles. They never ship in a library or binary; do not add to this list.
const LEGACY_DEV_EDGES: &[(&str, &str)] = &[("sal-codegen", "sal-burnin")];

#[derive(Debug, Clone, Default)]
struct DepSpec {
    package: Option<String>,
    path: Option<String>,
    git: Option<String>,
    workspace: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DepKind {
    Normal,
    Dev,
}

#[derive(Debug)]
struct Dep {
    key: String,
    kind: DepKind,
    spec: DepSpec,
}

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

/// Drops a trailing `# comment` that is not inside a string.
fn strip_comment(line: &str) -> &str {
    let mut in_str = false;
    for (i, ch) in line.char_indices() {
        match ch {
            '"' => in_str = !in_str,
            '#' if !in_str => return &line[..i],
            _ => {}
        }
    }
    line
}

fn unquote(v: &str) -> String {
    v.trim().trim_matches('"').to_string()
}

/// Parses `{ a = "x", b = true }` or a bare `"1.0"` version into a [`DepSpec`].
fn parse_spec(value: &str) -> DepSpec {
    let value = value.trim();
    let mut spec = DepSpec::default();
    let Some(inner) = value.strip_prefix('{').and_then(|v| v.strip_suffix('}')) else {
        return spec;
    };
    for part in inner.split(',') {
        if let Some((k, v)) = part.split_once('=') {
            apply_spec_key(&mut spec, k.trim(), v);
        }
    }
    spec
}

fn apply_spec_key(spec: &mut DepSpec, key: &str, value: &str) {
    match key {
        "package" => spec.package = Some(unquote(value)),
        "path" => spec.path = Some(unquote(value)),
        "git" => spec.git = Some(unquote(value)),
        "workspace" => spec.workspace = value.trim() == "true",
        _ => {}
    }
}

/// The dependency kind of a section header (`dependencies`, `target.'cfg(..)'.dev-dependencies`,
/// `workspace.dependencies`, ...) plus the table-form dependency name, if any.
fn dep_section(section: &str) -> Option<(DepKind, Option<String>)> {
    for (table, kind) in [
        ("dev-dependencies", DepKind::Dev),
        ("build-dependencies", DepKind::Normal),
        ("dependencies", DepKind::Normal),
    ] {
        if section == table || section.ends_with(&format!(".{table}")) {
            return Some((kind, None));
        }
        if let Some(pos) = section.find(&format!("{table}.")) {
            let before_ok = pos == 0 || section[..pos].ends_with('.');
            if before_ok {
                return Some((kind, Some(section[pos + table.len() + 1..].to_string())));
            }
        }
    }
    None
}

/// Every dependency entry of a manifest, in order.
fn parse_deps(text: &str) -> Vec<Dep> {
    let mut deps: Vec<Dep> = Vec::new();
    let mut section: Option<(DepKind, Option<String>)> = None;
    for raw in text.lines() {
        let line = strip_comment(raw).trim();
        if line.starts_with('[') {
            let name = line.trim_matches(|c| c == '[' || c == ']').trim();
            section = dep_section(name);
            if let Some((kind, Some(key))) = &section {
                deps.push(Dep { key: key.clone(), kind: *kind, spec: DepSpec::default() });
            }
            continue;
        }
        let (Some((kind, table)), Some((k, v))) = (&section, line.split_once('=')) else { continue };
        let key = k.trim().trim_matches('"');
        if table.is_some() {
            if let Some(last) = deps.last_mut() {
                apply_spec_key(&mut last.spec, key, v);
            }
        } else if let Some(name) = key.strip_suffix(".workspace") {
            let spec = DepSpec { workspace: v.trim() == "true", ..DepSpec::default() };
            deps.push(Dep { key: name.to_string(), kind: *kind, spec });
        } else {
            deps.push(Dep { key: key.to_string(), kind: *kind, spec: parse_spec(v) });
        }
    }
    deps
}

/// `members = [ ... ]` of the root manifest.
fn workspace_members(root_text: &str) -> Vec<String> {
    let start = root_text.find("members").expect("workspace members");
    let open = start + root_text[start..].find('[').expect("members [");
    let close = open + root_text[open..].find(']').expect("members ]");
    root_text[open + 1..close].split(',').map(unquote).filter(|m| !m.is_empty()).collect()
}

/// The `package.name` of a crate manifest.
fn package_name(text: &str) -> String {
    let mut in_package = false;
    for raw in text.lines() {
        let line = strip_comment(raw).trim();
        if line.starts_with('[') {
            in_package = line == "[package]";
        } else if in_package && let Some(v) = line.strip_prefix("name").and_then(|r| r.trim().strip_prefix('=')) {
            return unquote(v);
        }
    }
    panic!("manifest without [package] name")
}

/// Resolves `name.workspace = true` against `[workspace.dependencies]`.
fn resolve(dep: &Dep, workspace_deps: &BTreeMap<String, DepSpec>) -> DepSpec {
    if dep.spec.workspace {
        return workspace_deps.get(&dep.key).cloned().unwrap_or_else(|| panic!("`{}` not in [workspace.dependencies]", dep.key));
    }
    dep.spec.clone()
}

fn is_sace(crate_name: &str, spec: &DepSpec) -> bool {
    let name = spec.package.as_deref().unwrap_or(crate_name);
    name == "sal-sace"
        || name.starts_with("sace-")
        || name.starts_with("sace_")
        || spec.path.as_deref().is_some_and(|p| p.trim_end_matches('/').ends_with("sal-sace"))
        || spec.git.as_deref().is_some_and(|g| g.contains("sace-dev/sace"))
}

struct Workspace {
    /// Package name -> (crate dir, its dependencies).
    crates: BTreeMap<String, (PathBuf, Vec<Dep>)>,
    workspace_deps: BTreeMap<String, DepSpec>,
}

fn load_workspace() -> Workspace {
    let root = workspace_root();
    let root_text = read(&root.join("Cargo.toml"));
    let mut workspace_deps = BTreeMap::new();
    for dep in parse_deps(&root_text) {
        workspace_deps.insert(dep.key.clone(), dep.spec);
    }
    let mut crates = BTreeMap::new();
    for member in workspace_members(&root_text) {
        let dir = root.join(&member);
        let text = read(&dir.join("Cargo.toml"));
        crates.insert(package_name(&text), (dir, parse_deps(&text)));
    }
    Workspace { crates, workspace_deps }
}

impl Workspace {
    /// The workspace crate a path dependency (relative to `base`) points at, if any.
    fn path_target(&self, base: &Path, crate_name: &str, spec: &DepSpec) -> Option<String> {
        let path = spec.path.as_deref()?;
        let target = fs::canonicalize(base.join(path)).ok()?;
        let found = self.crates.iter().find(|(_, (dir, _))| fs::canonicalize(dir).ok().as_ref() == Some(&target));
        Some(found.map_or_else(|| spec.package.clone().unwrap_or_else(|| crate_name.to_string()), |(n, _)| n.clone()))
    }

    /// Every SACE dependency reachable from `start`, as a `a -> b -> sace-x` chain.
    fn sace_paths(&self, start: &str, include_dev: bool) -> Vec<String> {
        let mut found = Vec::new();
        let mut seen = BTreeSet::new();
        let mut stack = vec![(start.to_string(), vec![start.to_string()], true)];
        while let Some((name, chain, is_root)) = stack.pop() {
            if !seen.insert((name.clone(), is_root)) {
                continue;
            }
            let Some((dir, deps)) = self.crates.get(&name) else { continue };
            for dep in deps {
                if dep.kind == DepKind::Dev && !(is_root && include_dev) {
                    continue;
                }
                let spec = resolve(dep, &self.workspace_deps);
                let base = if dep.spec.workspace { workspace_root() } else { dir.clone() };
                let mut next = chain.clone();
                next.push(dep.key.clone());
                if is_sace(&dep.key, &spec) {
                    found.push(next.join(" -> "));
                } else if let Some(target) = self.path_target(&base, &dep.key, &spec) {
                    if dep.kind == DepKind::Dev && LEGACY_DEV_EDGES.contains(&(start, target.as_str())) {
                        continue;
                    }
                    stack.push((target, next, false));
                }
            }
        }
        found
    }
}

#[test]
fn manifest_reader_understands_every_dependency_form() {
    let text = "[package]\nname = \"x\" # c\n[dependencies]\na = \"1\"\nb.workspace = true\n\
                c = { path = \"../c\", package = \"sace-engine\" }\n\
                [target.'cfg(unix)'.build-dependencies]\nd = { git = \"https://github.com/sace-dev/sace.git\" }\n\
                [dev-dependencies.e]\npath = \"../sal-sace\"\n";
    assert_eq!(package_name(text), "x");
    let deps = parse_deps(text);
    let keys: Vec<(&str, DepKind)> = deps.iter().map(|d| (d.key.as_str(), d.kind)).collect();
    assert_eq!(keys, [("a", DepKind::Normal), ("b", DepKind::Normal), ("c", DepKind::Normal), ("d", DepKind::Normal), ("e", DepKind::Dev)]);
    assert!(deps[1].spec.workspace);
    let sace: Vec<bool> = deps.iter().map(|d| is_sace(&d.key, &d.spec)).collect();
    assert_eq!(sace, [false, false, true, true, true]);
    assert!(is_sace("sal-sace", &DepSpec::default()) && is_sace("sace-model", &DepSpec::default()));
}

#[test]
fn guarded_crates_never_depend_on_sace() {
    let ws = load_workspace();
    for required in REQUIRED_GUARDED {
        assert!(ws.crates.contains_key(*required), "guarded crate `{required}` is not a workspace member");
    }
    assert!(ws.workspace_deps.contains_key("sal-sace"), "self-check: root manifest must parse");
    assert!(!ws.sace_paths("sal-sace", false).is_empty(), "self-check: the adapter itself must be detected");
    let mut violations = Vec::new();
    for name in ws.crates.keys().filter(|n| !SACE_ADAPTERS.contains(&n.as_str())) {
        violations.extend(ws.sace_paths(name, true));
    }
    assert!(violations.is_empty(), "SAL crates must not depend on SACE:\n{}", violations.join("\n"));
}

#[test]
fn legacy_dev_edges_are_still_dev_only() {
    let ws = load_workspace();
    for (from, to) in LEGACY_DEV_EDGES {
        let (_, deps) = ws.crates.get(*from).unwrap_or_else(|| panic!("no crate `{from}`"));
        let kinds: Vec<DepKind> = deps.iter().filter(|d| d.key == *to).map(|d| d.kind).collect();
        assert!(kinds.iter().all(|k| *k == DepKind::Dev), "`{from}` -> `{to}` must stay a dev-dependency");
    }
}
