mod common;

use common::{check_sal, node_available, parse_wasm_sections, run_node_wasm_with_loader};
use sal_codegen::compile_module_wasm;

#[test]
fn compiles_and_executes_bank_wasm() {
    let src = include_str!("../../../examples/bank.sal");
    let module = check_sal(src);

    let artifact = compile_module_wasm(&module).expect("compile bank.sal to wasm");
    eprintln!("bank.sal wasm size: {} bytes", artifact.bytes.len());
    let sections = parse_wasm_sections(&artifact.bytes);
    let section_ids: Vec<u8> = sections.iter().map(|(id, _)| *id).collect();
    assert_eq!(section_ids, vec![1, 3, 5, 6, 7, 10]);
    for (id, len) in sections {
        assert!(len > 0, "section {id} must be non-empty");
    }
    assert!(artifact.exports.contains(&"transferDemo".to_string()));
    assert!(artifact.exports.contains(&"fibonacci".to_string()));
    assert!(artifact.exports.contains(&"applyTransfer".to_string()));
    assert!(artifact.js_loader.contains("export async function instantiateSal"));
    assert!(artifact.js_loader.contains("transferDemo:"));
    assert!(artifact.js_loader.contains("fibonacci:"));

    if node_available() {
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            true,
            "if (e.transferDemo(1000n, 250n) !== 250n) throw new Error('transferDemo(1000,250)');\n\
             if (e.transferDemo(100n, 250n) !== -2n) throw new Error('transferDemo(100,250)');\n\
             if (e.transferDemo(100n, -5n) !== -1n) throw new Error('transferDemo(100,-5)');\n\
             if (e.fibonacci(40n) !== 102334155n) throw new Error('fibonacci(40)');\n\
             if (loaded.transferDemo(1000, 250) !== 250n) throw new Error('js_loader transferDemo');\n\
             if (loaded.fibonacci(40) !== 102334155n) throw new Error('js_loader fibonacci');\n\
             for (let k = 0; k < 200; k++) {\n\
               if (e.transferDemo(500n, 125n) !== 125n) throw new Error('stack leak check');\n\
             }",
        );
    }
}

#[test]
fn compiles_and_executes_plc_interlock_wasm() {
    let src = include_str!("../../../examples/plc_interlock.sal");
    let module = check_sal(src);

    let artifact = compile_module_wasm(&module).expect("compile plc_interlock.sal to wasm");
    let sections = parse_wasm_sections(&artifact.bytes);
    let section_ids: Vec<u8> = sections.iter().map(|(id, _)| *id).collect();
    assert_eq!(section_ids, vec![1, 3, 5, 6, 7, 10]);
    assert!(artifact.exports.contains(&"pressMotorAllowed".to_string()));
    assert!(artifact.exports.contains(&"pressScan".to_string()));

    if node_available() {
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            true,
            "if (e.pressMotorAllowed(1n, 1n, 1n, 50n, 100n) !== 0n) throw new Error('estop');\n\
             if (e.pressMotorAllowed(0n, 1n, 1n, 120n, 100n) !== 0n) throw new Error('overpressure');\n\
             if (e.pressMotorAllowed(0n, 1n, 1n, 80n, 100n) !== 1n) throw new Error('safe run');\n\
             if (loaded.pressMotorAllowed(0, 1, 1, 80, 100) !== 1n) throw new Error('js_loader safe');\n\
             const mem = new BigInt64Array(e.memory.buffer);\n\
             mem[0] = 0n; mem[1] = 1n; mem[2] = 1n; mem[3] = 80n;\n\
             e.pressScan(0, 100n, 64);\n\
             if (mem[8] !== 1n || mem[9] !== 0n || mem[10] !== 0n) throw new Error('pressScan safe');\n\
             mem[0] = 1n;\n\
             e.pressScan(0, 100n, 64);\n\
             if (mem[8] !== 0n || mem[9] !== 1n || mem[10] !== 1n) throw new Error('pressScan estop');",
        );
    }
}

#[test]
fn executes_f64_unit_bool_and_es_loader_wasm() {
    let src = r#"
unit Meters: Float

record Vec2
  x: Meters
  y: Meters
end

function negateAndScale(edit v: Vec2, factor: Float) returns Unit
  effects none
do
  v.x = -(v.x as Float * factor) Meters
  v.y = (v.y as Float / factor) Meters
  return
end

function computeNormSquared(ax: Float, ay: Float, scale: Float) returns Float
  effects none
do
  let mut pt = Vec2(x: ax Meters, y: ay Meters)
  negateAndScale(edit pt, scale)
  let dx = pt.x as Float
  let dy = pt.y as Float
  return dx * dx + dy * dy
end

function logicCheck(a: Bool, b: Bool) returns Int
  effects none
do
  if not a or b
    return 1
  end
  return 0
end
"#;
    let module = check_sal(src);

    let artifact = compile_module_wasm(&module).expect("compile float module to wasm");
    let _ = parse_wasm_sections(&artifact.bytes);

    if node_available() {
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            true,
            "const r = e.computeNormSquared(3.0, 8.0, 2.0);\n\
             if (Math.abs(r - 52.0) > 1e-9) throw new Error('computeNormSquared=' + r);\n\
             const r2 = loaded.computeNormSquared(3.0, 8.0, 2.0);\n\
             if (Math.abs(r2 - 52.0) > 1e-9) throw new Error('js_loader computeNormSquared=' + r2);\n\
             if (e.logicCheck(1n, 0n) !== 0n) throw new Error('logicCheck(T,F)');\n\
             if (e.logicCheck(0n, 0n) !== 1n) throw new Error('logicCheck(F,F)');\n\
             if (e.logicCheck(1n, 1n) !== 1n) throw new Error('logicCheck(T,T)');",
        );
    }
}
