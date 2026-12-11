use sal_codegen::{EmitTarget, compile_module_wasm, emit_module};
use sal_core::{check_module, parse_module};

const SOURCE: &str = "
record Alpha
  nested: Zulu
end
record Beta
  field: Measure
end
unit Measure: Int32
record Zulu
  field: Int32
end
function entry() returns Int32 do return zuluValue() end
function zuluValue() returns Int32 do return 1 as Int32 end
function alphaValue() returns Int32 do return 2 as Int32 end
";

#[test]
fn declaration_permutation_preserves_artifacts() -> Result<(), Box<dyn std::error::Error>> {
    let module = parse_module(SOURCE)?;
    check_module(&module)?;
    let mut reversed = module.clone();
    reversed.items.reverse();
    let wasm = compile_module_wasm(&module)?;
    let reversed_wasm = compile_module_wasm(&reversed)?;
    assert_eq!(wasm.bytes, reversed_wasm.bytes);
    assert_eq!(wasm.exports, reversed_wasm.exports);
    assert_eq!(wasm.js_loader, reversed_wasm.js_loader);
    for target in [
        EmitTarget::C,
        EmitTarget::Rust,
        EmitTarget::Swift,
        EmitTarget::Kotlin,
        EmitTarget::Js,
        EmitTarget::St,
        EmitTarget::Wgsl,
    ] {
        assert_eq!(
            emit_module(&module, target)?,
            emit_module(&reversed, target)?,
            "{target:?}"
        );
    }
    Ok(())
}

fn assert_order(output: &str, declarations: &[&str]) {
    let mut remaining = output;
    for declaration in declarations {
        let (_, tail) = remaining
            .split_once(declaration)
            .unwrap_or_else(|| panic!("missing or out-of-order declaration {declaration}"));
        remaining = tail;
    }
}

#[test]
fn dependencies_precede_users_with_lexical_ties() -> Result<(), Box<dyn std::error::Error>> {
    let module = parse_module(SOURCE)?;
    let c = emit_module(&module, EmitTarget::C)?;
    assert_order(&c, &["} Beta;", "} Zulu;", "} Alpha;"]);
    let st = emit_module(&module, EmitTarget::St)?;
    assert_order(&st, &["TYPE Beta :", "TYPE Zulu :", "TYPE Alpha :"]);
    assert_order(
        &st,
        &["FUNCTION alphaValue :", "FUNCTION zuluValue :", "FUNCTION entry :"],
    );
    let wgsl = emit_module(&module, EmitTarget::Wgsl)?;
    assert_order(
        &wgsl,
        &[
            "alias Measure",
            "struct Beta",
            "struct Zulu",
            "struct Alpha",
        ],
    );
    assert_order(&wgsl, &["fn alphaValue(", "fn zuluValue(", "fn entry("]);
    Ok(())
}
