//! Importing `.sal` sources/repositories into SACE snapshots and projecting containers back to text.

use crate::refs::returns_fn_value;
use crate::validate::{resolve_ref_edges, visibility_label};
use crate::{LANGUAGE, SalAdapter};
use sace_model::{
    Container, ContainerId, Contract, ProjectedContainer, Snapshot, SymbolId, SymbolMapEntry,
    SymbolVersion,
};
use sal_core::{
    Item, Module, SymbolContract, extract_contract, extract_module_contracts, parse_item,
    parse_module, pretty_print_item, qualify,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const SKIP_DIRS: &[&str] = &[".git", "target", "node_modules", "vendor", "dist", ".sace"];

/// Import multiple `(rel_path -> source)` `.sal` files into one linked SACE `Snapshot`.
pub fn load_map_snapshot(files: &BTreeMap<String, String>) -> Result<Snapshot, String> {
    let mut symbols: BTreeMap<SymbolId, SymbolVersion> = BTreeMap::new();
    let mut containers: BTreeMap<ContainerId, Container> = BTreeMap::new();
    let mut parsed_items: Vec<(SymbolId, Item)> = Vec::new();
    let mut name_to_id: BTreeMap<String, SymbolId> = BTreeMap::new();
    // Choice variants resolve to their choice, so `ns::Red` / `case Red` pull it in.
    let mut variant_owners: Vec<(String, SymbolId)> = Vec::new();

    for (path_meta, src) in files {
        let module = parse_module(src).map_err(|e| format!("{path_meta}: {e}"))?;
        let container_id = format!("ctr:{path_meta}");
        let mut container = Container::new(&container_id, LANGUAGE, "module", path_meta, false);

        for (idx, item) in module.items.into_iter().enumerate() {
            // Namespaced symbols are identified by their qualified `a::b::name`.
            let qualified = item.qualified_name();
            let sym_id = format!("sal:{}:{qualified}", item.namespace());
            if let Some(existing) = symbols.get(&sym_id) {
                return Err(format!(
                    "{path_meta}:{}: duplicate {} `{}` (`{sym_id}` already defined in `{}`)",
                    item.span().line,
                    item.kind_name(),
                    qualified,
                    existing.container_id,
                ));
            }
            name_to_id.insert(qualified.clone(), sym_id.clone());
            if let Item::Choice(choice) = &item {
                variant_owners.extend(choice.variants.iter().map(|v| (qualify(&choice.namespace, &v.name), sym_id.clone())));
            }
            container.members.push(sym_id.clone());

            let sc = extract_contract(&item);
            let body = pretty_print_item(&item);
            let mut sv = SymbolVersion {
                symbol_id: sym_id.clone(),
                alive: true,
                language: LANGUAGE.to_string(),
                kind: item.kind_name().to_string(),
                display_name: qualified.clone(),
                namespace: item.namespace().to_string(),
                container_id: container_id.clone(),
                parent_id: None,
                // @sace-calls visibility_label
                visibility: visibility_label(&item).to_string(),
                body,
                doc: String::new(),
                contract: Contract::new(LANGUAGE, sc.surface),
                refs: BTreeSet::new(),
                order_rank: idx as u64,
                body_hash: String::new(),
                version_hash: String::new(),
                body_commit: String::new(),
                meta_commit: String::new(),
                last_commit: String::new(),
                sym_ver: 0,
                source_line: Some(item.span().line),
            };
            sv.rehash();
            symbols.insert(sym_id.clone(), sv);
            parsed_items.push((sym_id, item));
        }

        container.rehash();
        containers.insert(container_id, container);
    }

    for (variant, owner) in variant_owners {
        name_to_id.entry(variant).or_insert(owner);
    }
    // @sace-calls returns_fn_value
    let fn_returning: BTreeSet<SymbolId> =
        parsed_items.iter().filter(|(_, item)| returns_fn_value(item)).map(|(id, _)| id.clone()).collect();
    for (sym_id, item) in &parsed_items {
        if let Some(sv) = symbols.get_mut(sym_id) {
            sv.refs = resolve_ref_edges(item, &name_to_id, &|id| fn_returning.contains(id));
            sv.rehash();
        }
    }

    Ok(Snapshot::from_maps(symbols, containers))
}

/// Import a single `.sal` source string into a SACE `Snapshot` (zero disk I/O).
pub fn load_source_snapshot(path_meta: &str, src: &str) -> Result<Snapshot, String> {
    let mut files = BTreeMap::new();
    files.insert(path_meta.to_string(), src.to_string());
    load_map_snapshot(&files)
}

/// Contracts for every live SAL symbol, with facts derived over the whole snapshot.
pub fn load_symbol_contracts(
    snapshot: &Snapshot,
) -> Result<BTreeMap<SymbolId, SymbolContract>, String> {
    let mut ids = Vec::new();
    let mut items = Vec::new();
    for (id, sv) in snapshot.live_symbols() {
        if sv.language == LANGUAGE {
            items.push(parse_item(&sv.body).map_err(|e| format!("{id}: {e}"))?);
            ids.push(id.clone());
        }
    }
    let contracts = extract_module_contracts(&Module { items });
    Ok(ids.into_iter().zip(contracts).collect())
}

fn collect_sal_files(
    root: &Path,
    dir: &Path,
    out: &mut BTreeMap<String, String>,
) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("read_dir `{}`: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            if let Some(name) = path.file_name().and_then(|n| n.to_str())
                && SKIP_DIRS.contains(&name)
            {
                continue;
            }
            collect_sal_files(root, &path, out)?;
        } else if path.is_file()
            && let Ok(rel) = path.strip_prefix(root)
        {
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            if SalAdapter::is_sal_path(&rel_str) {
                let text = fs::read_to_string(&path)
                    .map_err(|e| format!("read `{}`: {e}", path.display()))?;
                out.insert(rel_str, text);
            }
        }
    }
    Ok(())
}

pub fn load_repo_snapshot(repo_root: &str) -> Result<Snapshot, String> {
    let root = Path::new(repo_root);
    let mut files = BTreeMap::new();
    collect_sal_files(root, root, &mut files)?;
    load_map_snapshot(&files)
}

pub fn load_files_snapshot(repo_root: &str, rel_paths: &[String]) -> Result<Snapshot, String> {
    let root = Path::new(repo_root);
    let mut files = BTreeMap::new();
    for rel in rel_paths {
        if !SalAdapter::is_sal_path(rel) {
            continue;
        }
        let full = root.join(rel);
        let text =
            fs::read_to_string(&full).map_err(|e| format!("read `{}`: {e}", full.display()))?;
        files.insert(rel.replace('\\', "/"), text);
    }
    load_map_snapshot(&files)
}

pub fn render_container_projection(
    snapshot: &Snapshot,
    container_id: &ContainerId,
) -> Result<ProjectedContainer, String> {
    let ctr = snapshot
        .containers
        .get(container_id)
        .ok_or_else(|| format!("unknown container `{container_id}`"))?;
    let mut text = String::new();
    let mut entries = Vec::new();
    let mut line_offset: u32 = 0;

    for sym_id in &ctr.members {
        let Some(sv) = snapshot.symbols.get(sym_id) else {
            continue;
        };
        if !sv.alive {
            continue;
        }
        if !text.is_empty() {
            text.push('\n');
            line_offset += 1;
        }
        let start_byte = text.len();
        text.push_str(&sv.body);
        if !text.ends_with('\n') {
            text.push('\n');
        }
        let end_byte = text.len();
        let sym_lines = sv.body.lines().count() as u32;
        entries.push(SymbolMapEntry {
            start_byte,
            end_byte,
            symbol_id: Some(sym_id.clone()),
            line_offset,
        });
        line_offset += sym_lines;
    }

    let mut files = BTreeMap::new();
    files.insert(ctr.path_meta.clone(), text);
    let mut maps = BTreeMap::new();
    maps.insert(ctr.path_meta.clone(), entries);
    Ok(ProjectedContainer { files, maps })
}
