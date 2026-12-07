use sal_codegen::compile_module_wasm;
use sal_core::{check_module, parse_module};
use std::io::Write;
use std::process::{Command, Stdio};

fn read_u32_leb(bytes: &[u8], pos: &mut usize) -> u32 {
    let mut result = 0u32;
    let mut shift = 0u32;
    loop {
        let b = bytes[*pos];
        *pos += 1;
        result |= u32::from(b & 0x7F) << shift;
        if b & 0x80 == 0 {
            return result;
        }
        shift += 7;
    }
}

fn parse_wasm_sections(bytes: &[u8]) -> Vec<(u8, usize)> {
    assert!(bytes.len() >= 8, "WASM binary shorter than 8-byte header");
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0", "invalid WASM 1.0 header");
    let mut pos = 8;
    let mut sections = Vec::new();
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = read_u32_leb(bytes, &mut pos) as usize;
        assert!(pos + len <= bytes.len(), "section {id} truncated");
        sections.push((id, len));
        pos += len;
    }
    assert_eq!(pos, bytes.len());
    sections
}

fn encode_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn node_available() -> bool {
    Command::new("node")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

fn run_node_wasm_check(wasm_bytes: &[u8], js_loader: Option<&str>, script_body: &str) {
    let hex = encode_hex(wasm_bytes);
    let loader_hex = js_loader.map(|s| encode_hex(s.as_bytes())).unwrap_or_default();
    let payload = format!("{hex}\n{loader_hex}\n");
    let js = format!(
        "const fs = require('fs');\n\
         const [hex, loaderHex] = fs.readFileSync(0, 'utf8').split('\\n');\n\
         const bytes = Uint8Array.from(Buffer.from(hex.trim(), 'hex'));\n\
         (async () => {{\n\
           const {{ instance }} = await WebAssembly.instantiate(bytes, {{}});\n\
           const e = instance.exports;\n\
           let loaded = null;\n\
           if (loaderHex && loaderHex.trim().length > 0) {{\n\
             const loaderSrc = Buffer.from(loaderHex.trim(), 'hex').toString('utf8');\n\
             const url = 'data:text/javascript;base64,' + Buffer.from(loaderSrc, 'utf8').toString('base64');\n\
             const mod = await import(url);\n\
             loaded = await mod.instantiateSal(bytes);\n\
           }}\n\
           {script_body}\n\
         }})().catch((err) => {{ console.error(err); process.exit(1); }});\n"
    );
    let mut child = Command::new("node")
        .arg("-e")
        .arg(js)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn node");
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(payload.as_bytes()).expect("write payload");
    }
    let output = child.wait_with_output().expect("wait node");
    assert!(
        output.status.success(),
        "node WASM execution failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

#[test]
fn compiles_and_executes_bank_wasm() {
    let src = include_str!("../../../examples/bank.sal");
    let module = parse_module(src).expect("parse bank.sal");
    check_module(&module).expect("check bank.sal");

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
        run_node_wasm_check(
            &artifact.bytes,
            Some(&artifact.js_loader),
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
    let module = parse_module(src).expect("parse plc_interlock.sal");
    check_module(&module).expect("check plc_interlock.sal");

    let artifact = compile_module_wasm(&module).expect("compile plc_interlock.sal to wasm");
    let sections = parse_wasm_sections(&artifact.bytes);
    let section_ids: Vec<u8> = sections.iter().map(|(id, _)| *id).collect();
    assert_eq!(section_ids, vec![1, 3, 5, 6, 7, 10]);
    assert!(artifact.exports.contains(&"pressMotorAllowed".to_string()));
    assert!(artifact.exports.contains(&"pressScan".to_string()));

    if node_available() {
        run_node_wasm_check(
            &artifact.bytes,
            Some(&artifact.js_loader),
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
    let module = parse_module(src).expect("parse float test module");
    check_module(&module).expect("check float test module");

    let artifact = compile_module_wasm(&module).expect("compile float module to wasm");
    let _ = parse_wasm_sections(&artifact.bytes);

    if node_available() {
        run_node_wasm_check(
            &artifact.bytes,
            Some(&artifact.js_loader),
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
