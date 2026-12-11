//! Native `test` runner used by `sal test`: every `test` item is compiled as a zero-parameter
//! `Unit` function (after namespace resolution) and executed through the Cranelift JIT.

use super::{JitBuildState, JitError, monomorphize};
use sal_core::ast::{Item, Module};
use std::time::Instant;

/// Symbol prefix of synthesized test functions; `#` never appears in a SAL identifier.
const TEST_FN_PREFIX: &str = "__sal_test#";

/// `(qualified test name, Ok(()) | Err(failure message))` for every `test` item, in order.
pub type TestOutcomes = Vec<(String, Result<(), String>)>;

/// Compile every `test` item as a zero-parameter `Unit` function and run each one through the
/// Cranelift JIT in declaration order, returning `(qualified test name, outcome)` pairs.
/// A failing `assert` / `assertEq` or any runtime trap yields `Err(message)` for that test only.
// @sace-calls monomorphize
pub fn run_module_tests_native(sal_mod: &Module) -> Result<TestOutcomes, JitError> {
    let start = Instant::now();
    let resolved = monomorphize(sal_mod)?;
    let mut names = Vec::new();
    let mut items = Vec::with_capacity(resolved.items.len());
    for item in resolved.items {
        if let Item::Test(test) = item {
            let mut decl = test.as_fn();
            decl.sig.name = format!("{TEST_FN_PREFIX}{}", names.len());
            decl.sig.namespace.clear();
            names.push(test.name);
            items.push(Item::Fn(decl));
        } else {
            items.push(item);
        }
    }
    let module = Module { items };
    let compiled = JitBuildState::prepare(&module)?.finish(start)?;
    Ok(names
        .into_iter()
        .enumerate()
        .map(|(idx, name)| {
            crate::runtime::reset_runtime_state();
            let outcome = compiled
                .call_i64(&format!("{TEST_FN_PREFIX}{idx}"), &[])
                .map(|_| ())
                .map_err(|e| format!("test `{name}` failed: {e}"));
            (name, outcome)
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::super::*;
    use cranelift_codegen::binemit::Reloc;
    use sal_core::{check_module, parse_module};

    #[test]
    fn jit_literals_use_long_range_relocations() -> Result<(), String> {
        let src = "function entry() returns Int\n  effects none\ndo\n  let d: Decimal = 0.125\n  let s = \"hello-reloc\"\n  return stringLength(s) + decimalMantissa(d)\nend\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        check_module(&module).map_err(|e| e.to_string())?;

        let mut state = JitBuildState::prepare(&module).map_err(|e| e.to_string())?;
        assert!(!state.jit_module.isa().flags().use_colocated_libcalls(), "colocated libcalls must be disabled");
        if cfg!(target_arch = "x86_64") {
            assert!(state.jit_module.isa().flags().is_pic(), "x86_64 JIT must enable PIC");
        }
        let mut func_ids = BTreeMap::new();
        let mut fn_sigs = BTreeMap::new();
        let mut declared = Vec::new();
        for f in &state.fns {
            let (clif_sig, _, ret_ty) = state.make_sig(&f.sig, false);
            let id = state.jit_module.declare_function(&f.sig.name, Linkage::Export, &clif_sig).map_err(|e| e.to_string())?;
            func_ids.insert(f.sig.name.clone(), id);
            fn_sigs.insert(f.sig.name.clone(), &f.sig);
            declared.push((*f, clif_sig, ret_ty));
        }
        let env = LowerEnv {
            units: &state.units, records: &state.records, record_decls: &state.record_decls,
            choice_decls: &state.choice_decls, choices: &state.choices, variants: &state.variants,
            func_ids: &func_ids, fn_sigs: &fn_sigs, ptr_ty: state.ptr_ty,
            frontend_config: state.frontend_config, module_uses_decimal: state.module_uses_decimal, mode: ClifTargetMode::Jit,
            uses_own: state.uses_own,
        };
        let mut cache = BuiltinCache::new(ClifTargetMode::Jit.data_linkage());
        let mut ctx = state.jit_module.make_context();
        let mut fn_ctx = FunctionBuilderContext::new();
        for (f, sig, ret_ty) in declared {
            ctx.func.signature = sig;
            lower_function(&mut ctx.func, &mut fn_ctx, &mut state.jit_module, &env, &mut cache, f, ret_ty).map_err(|e| e.to_string())?;
            let compiled = ctx.compile(state.jit_module.isa(), &mut cranelift_codegen::control::ControlPlane::default()).map_err(|e| format!("{e:?}"))?;
            for reloc in compiled.buffer.relocs() {
                assert!(
                    !matches!(reloc.kind, Reloc::X86PCRel4 | Reloc::Aarch64AdrPrelPgHi21),
                    "short-range reloc {:?} panics with TryFromIntError when >2 GiB apart",
                    reloc.kind
                );
            }
            state.jit_module.clear_context(&mut ctx);
        }
        let compiled = compile_module_native(&module).map_err(|e| e.to_string())?;
        assert_eq!(compiled.call_i64("entry", &[]).map_err(|e| e.to_string())?, 136);
        Ok(())
    }
}
