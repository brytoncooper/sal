//! WebAssembly 1.0 execution bridge wired directly to `crate::runtime`'s
//! exact `Decimal128` handle table via synchronous Node.js host RPC.

use super::WasmError;
use super::encode::WASM_HEADER;
use crate::runtime;
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write as _};
use std::process::{Command, Stdio};

const NODE_BRIDGE_JS: &str = r#"const fs = require('fs');
const one = Buffer.alloc(1);
function readLine() {
  const bytes = [];
  for (;;) {
    let n = 0;
    try { n = fs.readSync(0, one, 0, 1, null); }
    catch (e) { if (e && e.code === 'EAGAIN') continue; throw e; }
    if (n === 0) return null;
    if (one[0] === 10) break;
    bytes.push(one[0]);
  }
  return Buffer.from(bytes).toString('utf8').replace(/\r$/, '');
}
function writeLine(s) {
  const data = Buffer.from(s + '\n', 'utf8');
  let off = 0;
  while (off < data.length) {
    try { off += fs.writeSync(1, data, off, data.length - off); }
    catch (e) { if (e && e.code === 'EAGAIN') continue; throw e; }
  }
}
const fBuf = new ArrayBuffer(8);
const f64v = new Float64Array(fBuf), i64v = new BigInt64Array(fBuf);
const f32v = new Float32Array(fBuf), i32v = new Int32Array(fBuf);
const f64ToBits = (x) => { f64v[0] = x; return i64v[0]; };
const bitsToF64 = (b) => { i64v[0] = b; return f64v[0]; };
const f32ToBits = (x) => { f32v[0] = x; return BigInt(i32v[0]); };
const bitsToF32 = (b) => { i32v[0] = Number(BigInt.asIntN(32, b)); return f32v[0]; };
function rpc(op, ...vals) {
  writeLine('CALL ' + op + (vals.length ? ' ' + vals.join(' ') : ''));
  const reply = readLine();
  if (!reply || !reply.startsWith('RET ')) throw new Error('bad RPC reply');
  return BigInt(reply.slice(4));
}
const env = {
  sal_rt_has_arith_error: () => rpc('sal_rt_has_arith_error'),
  sal_rt_live_allocations: () => rpc('sal_rt_live_allocations'),
  sal_rt_dec_from_int: (a) => rpc('sal_rt_dec_from_int', a),
  sal_rt_dec_from_u64: (a) => rpc('sal_rt_dec_from_u64', a),
  sal_rt_dec_from_scaled: (a, b) => rpc('sal_rt_dec_from_scaled', a, b),
  sal_rt_dec_from_f64: (x) => rpc('sal_rt_dec_from_f64', f64ToBits(x)),
  sal_rt_dec_add: (a, b) => rpc('sal_rt_dec_add', a, b),
  sal_rt_dec_sub: (a, b) => rpc('sal_rt_dec_sub', a, b),
  sal_rt_dec_mul: (a, b) => rpc('sal_rt_dec_mul', a, b),
  sal_rt_dec_neg: (a) => rpc('sal_rt_dec_neg', a),
  sal_rt_dec_eq: (a, b) => rpc('sal_rt_dec_eq', a, b),
  sal_rt_dec_lt: (a, b) => rpc('sal_rt_dec_lt', a, b),
  sal_rt_dec_cmp: (a, b) => rpc('sal_rt_dec_cmp', a, b),
  sal_rt_dec_hash: (a, b) => rpc('sal_rt_dec_hash', a, b),
  sal_rt_dec_mantissa: (a) => rpc('sal_rt_dec_mantissa', a),
  sal_rt_dec_scale: (a) => rpc('sal_rt_dec_scale', a),
  sal_rt_dec_to_int: (a) => rpc('sal_rt_dec_to_int', a),
  sal_rt_dec_to_u64: (a) => rpc('sal_rt_dec_to_u64', a),
  sal_rt_dec_to_f64: (a) => bitsToF64(rpc('sal_rt_dec_to_f64', a)),
  sal_rt_dec_drop: (a) => rpc('sal_rt_dec_drop', a),
  sal_rt_dec_mark: () => rpc('sal_rt_dec_mark'),
  sal_rt_dec_keep: (a) => rpc('sal_rt_dec_keep', a),
  sal_rt_dec_release_from: (a, b) => rpc('sal_rt_dec_release_from', a, b),
};
const header = readLine();
if (!header) process.exit(1);
const [hex, fnName, pTags, rTag, argsCsv] = header.split('\t');
const wasmBytes = Uint8Array.from(Buffer.from(hex, 'hex'));
const rawArgs = argsCsv ? argsCsv.split(',').map((s) => BigInt(s)) : [];
const callArgs = rawArgs.map((v, i) => {
  const t = pTags[i];
  if (t === 'i') return Number(BigInt.asIntN(32, v));
  if (t === 'f') return bitsToF32(v);
  if (t === 'd') return bitsToF64(v);
  return v;
});
(async () => {
  const { instance } = await WebAssembly.instantiate(wasmBytes, { env });
  const fn = instance.exports[fnName];
  if (typeof fn !== 'function') { writeLine('ERR missing export ' + fnName); return; }
  try {
    const res = fn(...callArgs);
    let out = 0n;
    if (rTag === 'i') out = BigInt(res | 0);
    else if (rTag === 'l') out = BigInt(res);
    else if (rTag === 'f') out = f32ToBits(res);
    else if (rTag === 'd') out = f64ToBits(res);
    writeLine('OK ' + out.toString());
  } catch (err) {
    if (err instanceof WebAssembly.RuntimeError) writeLine('TRAP ' + err.message);
    else writeLine('ERR ' + String(err));
  }
})().catch((err) => { writeLine('ERR ' + String(err)); });
"#;

fn read_uleb32(bytes: &[u8], pos: &mut usize) -> Result<u32, WasmError> {
    let mut result = 0u32;
    let mut shift = 0u32;
    loop {
        let Some(&b) = bytes.get(*pos) else {
            return Err(WasmError::Module("unexpected EOF in WASM ULEB128".to_string()));
        };
        *pos += 1;
        result |= u32::from(b & 0x7F) << shift;
        if b & 0x80 == 0 {
            return Ok(result);
        }
        shift += 7;
        if 32 <= shift {
            return Err(WasmError::Module("invalid WASM ULEB128".to_string()));
        }
    }
}

fn val_type_tag(b: u8) -> Result<char, WasmError> {
    match b {
        0x7F => Ok('i'),
        0x7E => Ok('l'),
        0x7D => Ok('f'),
        0x7C => Ok('d'),
        _ => Err(WasmError::Module(format!("unknown WASM valtype 0x{b:02x}"))),
    }
}

fn parse_type_section(bytes: &[u8], mut p: usize) -> Result<Vec<(String, char)>, WasmError> {
    let count = read_uleb32(bytes, &mut p)?;
    let mut types = Vec::with_capacity(count as usize);
    for _ in 0..count {
        p += 1;
        let pc = read_uleb32(bytes, &mut p)?;
        let mut ptags = String::with_capacity(pc as usize);
        for _ in 0..pc {
            let b = *bytes.get(p).ok_or_else(|| WasmError::Module("truncated type".into()))?;
            p += 1;
            ptags.push(val_type_tag(b)?);
        }
        let rc = read_uleb32(bytes, &mut p)?;
        let rtag = if rc == 0 {
            'v'
        } else {
            let b = *bytes.get(p).ok_or_else(|| WasmError::Module("truncated ret".into()))?;
            p += rc as usize;
            val_type_tag(b)?
        };
        types.push((ptags, rtag));
    }
    Ok(types)
}

fn parse_export_sig(wasm_bytes: &[u8], fn_name: &str) -> Result<(String, char), WasmError> {
    if wasm_bytes.len() < 8 || wasm_bytes[..8] != WASM_HEADER {
        return Err(WasmError::Module("invalid WASM 1.0 header".to_string()));
    }
    let mut pos = 8usize;
    let mut types: Vec<(String, char)> = Vec::new();
    let mut import_fn_types: Vec<u32> = Vec::new();
    let mut def_fn_types: Vec<u32> = Vec::new();
    let mut target_fn_idx: Option<u32> = None;

    while pos < wasm_bytes.len() {
        let sec_id = wasm_bytes[pos];
        pos += 1;
        let sec_len = read_uleb32(wasm_bytes, &mut pos)? as usize;
        let end = pos.checked_add(sec_len).filter(|&e| e <= wasm_bytes.len()).ok_or_else(|| {
            WasmError::Module(format!("truncated WASM section {sec_id}"))
        })?;
        let mut p = pos;
        match sec_id {
            1 => types = parse_type_section(wasm_bytes, p)?,
            2 => {
                let count = read_uleb32(wasm_bytes, &mut p)?;
                for _ in 0..count {
                    let mlen = read_uleb32(wasm_bytes, &mut p)? as usize;
                    p += mlen;
                    let nlen = read_uleb32(wasm_bytes, &mut p)? as usize;
                    p += nlen;
                    let kind = *wasm_bytes.get(p).ok_or_else(|| WasmError::Module("truncated import".into()))?;
                    p += 1;
                    if kind == 0x00 {
                        import_fn_types.push(read_uleb32(wasm_bytes, &mut p)?);
                    } else {
                        return Err(WasmError::Module("unsupported non-function import".to_string()));
                    }
                }
            }
            3 => {
                let count = read_uleb32(wasm_bytes, &mut p)?;
                for _ in 0..count {
                    def_fn_types.push(read_uleb32(wasm_bytes, &mut p)?);
                }
            }
            7 => {
                let count = read_uleb32(wasm_bytes, &mut p)?;
                for _ in 0..count {
                    let nlen = read_uleb32(wasm_bytes, &mut p)? as usize;
                    let name_end = p.checked_add(nlen).filter(|&e| e <= end)
                        .ok_or_else(|| WasmError::Module("truncated export name".into()))?;
                    let name = std::str::from_utf8(&wasm_bytes[p..name_end])
                        .map_err(|_| WasmError::Module("invalid UTF-8 export name".into()))?;
                    p = name_end;
                    let kind = *wasm_bytes.get(p).ok_or_else(|| WasmError::Module("truncated export kind".into()))?;
                    p += 1;
                    let idx = read_uleb32(wasm_bytes, &mut p)?;
                    if kind == 0x00 && name == fn_name {
                        target_fn_idx = Some(idx);
                    }
                }
            }
            _ => {}
        }
        pos = end;
    }

    let Some(fn_idx) = target_fn_idx else {
        return Err(WasmError::Module(format!("export `{fn_name}` not found in WASM binary")));
    };
    let idx_u = fn_idx as usize;
    let type_idx = if idx_u < import_fn_types.len() {
        import_fn_types[idx_u]
    } else {
        *def_fn_types
            .get(idx_u - import_fn_types.len())
            .ok_or_else(|| WasmError::Module(format!("invalid function index for `{fn_name}`")))?
    };
    types
        .get(type_idx as usize)
        .cloned()
        .ok_or_else(|| WasmError::Module(format!("invalid type index for `{fn_name}`")))
}

fn dispatch_rt_call(line: &str) -> Result<i64, WasmError> {
    let mut parts = line.split_whitespace();
    let _call = parts.next();
    let Some(op) = parts.next() else {
        return Err(WasmError::Module("empty RPC op".to_string()));
    };
    let parse_arg = |s: Option<&str>| -> Result<i64, WasmError> {
        s.ok_or_else(|| WasmError::Module(format!("missing RPC arg for `{op}`")))?
            .parse::<i64>()
            .map_err(|e| WasmError::Module(format!("bad RPC arg for `{op}`: {e}")))
    };
    let res = match op {
        "sal_rt_has_arith_error" => runtime::sal_rt_has_arith_error(),
        "sal_rt_live_allocations" => runtime::sal_rt_live_allocations(),
        "sal_rt_dec_mark" => runtime::sal_rt_dec_mark(),
        "sal_rt_dec_from_int" => runtime::sal_rt_dec_from_int(parse_arg(parts.next())?),
        "sal_rt_dec_from_u64" => runtime::sal_rt_dec_from_u64(parse_arg(parts.next())?),
        "sal_rt_dec_from_scaled" => {
            runtime::sal_rt_dec_from_scaled(parse_arg(parts.next())?, parse_arg(parts.next())?)
        }
        "sal_rt_dec_from_f64" => {
            runtime::sal_rt_dec_from_f64(f64::from_bits(parse_arg(parts.next())?.cast_unsigned()))
        }
        "sal_rt_dec_add" => runtime::sal_rt_dec_add(parse_arg(parts.next())?, parse_arg(parts.next())?),
        "sal_rt_dec_sub" => runtime::sal_rt_dec_sub(parse_arg(parts.next())?, parse_arg(parts.next())?),
        "sal_rt_dec_mul" => runtime::sal_rt_dec_mul(parse_arg(parts.next())?, parse_arg(parts.next())?),
        "sal_rt_dec_neg" => runtime::sal_rt_dec_neg(parse_arg(parts.next())?),
        "sal_rt_dec_eq" => runtime::sal_rt_dec_eq(parse_arg(parts.next())?, parse_arg(parts.next())?),
        "sal_rt_dec_lt" => runtime::sal_rt_dec_lt(parse_arg(parts.next())?, parse_arg(parts.next())?),
        "sal_rt_dec_cmp" => runtime::sal_rt_dec_cmp(parse_arg(parts.next())?, parse_arg(parts.next())?),
        "sal_rt_dec_hash" => runtime::sal_rt_dec_hash(parse_arg(parts.next())?, parse_arg(parts.next())?),
        "sal_rt_dec_mantissa" => runtime::sal_rt_dec_mantissa(parse_arg(parts.next())?),
        "sal_rt_dec_scale" => runtime::sal_rt_dec_scale(parse_arg(parts.next())?),
        "sal_rt_dec_to_int" => runtime::sal_rt_dec_to_int(parse_arg(parts.next())?),
        "sal_rt_dec_to_u64" => runtime::sal_rt_dec_to_u64(parse_arg(parts.next())?),
        "sal_rt_dec_to_f64" => {
            runtime::sal_rt_dec_to_f64(parse_arg(parts.next())?).to_bits().cast_signed()
        }
        "sal_rt_dec_drop" => runtime::sal_rt_dec_drop(parse_arg(parts.next())?),
        "sal_rt_dec_keep" => runtime::sal_rt_dec_keep(parse_arg(parts.next())?),
        "sal_rt_dec_release_from" => {
            runtime::sal_rt_dec_release_from(parse_arg(parts.next())?, parse_arg(parts.next())?)
        }
        other => return Err(WasmError::Module(format!("unsupported WASM host import `{other}`"))),
    };
    Ok(res)
}

/// Execute an exported WebAssembly 1.0 function via Node.js with `"env"` imports
/// wired directly into `crate::runtime`'s exact `Decimal128` handle table.
pub fn run_wasm_with_runtime(
    wasm_bytes: &[u8],
    fn_name: &str,
    args: &[i64],
) -> Result<i64, WasmError> {
    let (p_tags, r_tag) = parse_export_sig(wasm_bytes, fn_name)?;
    if args.len() != p_tags.len() {
        return Err(WasmError::Module(format!(
            "function `{fn_name}` expects {} arg(s), got {}",
            p_tags.len(),
            args.len()
        )));
    }
    let mut hex = String::with_capacity(wasm_bytes.len() * 2);
    for b in wasm_bytes {
        let _ = write!(hex, "{b:02x}");
    }
    let args_csv = args.iter().map(i64::to_string).collect::<Vec<_>>().join(",");
    let top_mark = runtime::sal_rt_dec_mark();
    let _ = runtime::sal_rt_take_arith_error();

    let mut child = Command::new("node")
        .args(["-e", NODE_BRIDGE_JS])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| WasmError::Module(format!("failed to spawn node WASM runner: {e}")))?;

    let Some(mut stdin) = child.stdin.take() else {
        let _ = child.kill();
        let _ = child.wait();
        return Err(WasmError::Module("node runner missing stdin".to_string()));
    };
    let Some(stdout) = child.stdout.take() else {
        let _ = child.kill();
        let _ = child.wait();
        return Err(WasmError::Module("node runner missing stdout".to_string()));
    };
    if let Err(e) = writeln!(stdin, "{hex}\t{fn_name}\t{p_tags}\t{r_tag}\t{args_csv}")
        .and_then(|()| stdin.flush())
    {
        let _ = child.kill();
        let _ = child.wait();
        return Err(WasmError::Module(format!("failed sending WASM header: {e}")));
    }

    let mut reader = BufReader::new(stdout);
    let mut line = String::new();
    let result = loop {
        line.clear();
        let Ok(n) = reader.read_line(&mut line) else {
            break Err(WasmError::Module("failed reading from node WASM bridge".to_string()));
        };
        if n == 0 {
            break Err(WasmError::Module("node WASM bridge exited unexpectedly".to_string()));
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.starts_with("CALL ") {
            let reply = match dispatch_rt_call(trimmed) {
                Ok(v) => v,
                Err(e) => break Err(e),
            };
            if let Err(e) = writeln!(stdin, "RET {reply}").and_then(|()| stdin.flush()) {
                break Err(WasmError::Module(format!("failed writing RPC reply: {e}")));
            }
        } else if let Some(rest) = trimmed.strip_prefix("OK ") {
            break rest
                .parse::<i64>()
                .map_err(|e| WasmError::Module(format!("bad WASM return value `{rest}`: {e}")));
        } else if let Some(msg) = trimmed.strip_prefix("TRAP ") {
            break Err(WasmError::Trap {
                function: fn_name.to_string(),
                message: msg.to_string(),
            });
        } else if let Some(msg) = trimmed.strip_prefix("ERR ") {
            break Err(WasmError::Module(msg.to_string()));
        } else {
            break Err(WasmError::Module(format!("unexpected bridge line `{trimmed}`")));
        }
    };
    drop(stdin);
    let _ = child.wait();
    if result.is_err() {
        let _ = runtime::sal_rt_take_arith_error();
        let _ = runtime::sal_rt_dec_release_from(top_mark, -1);
    }
    result
}
