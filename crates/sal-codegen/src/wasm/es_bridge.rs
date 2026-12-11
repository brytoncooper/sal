//! ES2022 host loader generator for SAL WebAssembly 1.0 binaries, including a
//! standalone exact `BigInt` `Decimal128` host runtime when `"env"` imports are used.

use super::encode::ValType;
use std::fmt::Write as _;

/// One exported function as the loader sees it: name, `(parameter, value type)` pairs (the
/// loader names them positionally), and whether a trailing `sret` address is passed.
pub struct ExportSig<'a> {
    pub name: &'a str,
    pub params: Vec<(&'a str, ValType)>,
    pub sret: bool,
}

/// `sal_rt_dec_hash` over a host `[mantissa, scale]` pair, bit-identical to `runtime::decimal`:
/// trailing zeros stripped, then `[mantissa_lo, mantissa_hi, scale]` folded with the FNV-1a /
/// SplitMix64 `sal_rt_hash_mix`.
const JS_DEC_HASH_HOST: &str = r#"function salHostDecHash(acc, [m, s]) {
  const u = (x) => BigInt.asUintN(64, x);
  const mix = (h, word) => {
    let z = u(u(h) * 0x100000001b3n) ^ u(u(word) + 0x9e3779b97f4a7c15n);
    z = u((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n);
    z = u((z ^ (z >> 27n)) * 0x94d049bb133111ebn);
    return z ^ (z >> 31n);
  };
  while (0 < s && m % 10n === 0n) { m /= 10n; s--; }
  const bits = BigInt.asUintN(128, m);
  return BigInt.asIntN(64, [BigInt.asIntN(64, bits), BigInt.asIntN(64, bits >> 64n), BigInt(s)].reduce(mix, acc));
}
"#;

const JS_DECIMAL_HOST: &str = r#"export function createDecimalHost() {
  const MAX_COEFF = 10n ** 34n - 1n;
  const I64_MIN = -(1n << 63n), I64_MAX = (1n << 63n) - 1n, U64_MAX = (1n << 64n) - 1n;
  let nextId = 1n, arithErr = false;
  const decs = new Map(), handles = [], keepSet = new Set();
  const norm = (m, s) => {
    if (m === 0n) return [0n, 0];
    while (0 < s && m % 10n === 0n) { m /= 10n; s--; }
    if (s < 0 || 28 < s || m < -MAX_COEFF || MAX_COEFF < m) return null;
    return [m, s];
  };
  const alloc = (d) => {
    if (!d) { arithErr = true; return 0n; }
    const id = nextId++; decs.set(id, d); handles.push(id); return id;
  };
  const cmpVal = (a, b) => {
    const l = a[0] * (10n ** BigInt(b[1])), r = b[0] * (10n ** BigInt(a[1]));
    return l < r ? -1n : r < l ? 1n : 0n;
  };
  const parseF64 = (x) => {
    if (!Number.isFinite(x)) return null;
    let s = String(x).trim(), neg = false, exp = 0;
    if (s.startsWith('-')) { neg = true; s = s.slice(1); }
    const ei = s.search(/[eE]/);
    if (0 <= ei) { exp = Number(s.slice(ei + 1)); s = s.slice(0, ei); }
    const dot = s.indexOf('.');
    const digits = 0 <= dot ? s.slice(0, dot) + s.slice(dot + 1) : s;
    let scale = 0 <= dot ? (s.length - dot - 1) - exp : -exp;
    let m = BigInt(digits || '0');
    if (scale < 0) { m *= 10n ** BigInt(-scale); scale = 0; }
    return norm(neg ? -m : m, scale);
  };
  const fmtDec = ([m, s]) => {
    const neg = m < 0n, d = (neg ? -m : m).toString();
    if (s === 0) return (neg ? '-' : '') + d;
    const body = d.length <= s ? '0.' + '0'.repeat(s - d.length) + d : d.slice(0, d.length - s) + '.' + d.slice(d.length - s);
    return (neg ? '-' : '') + body;
  };
  const env = {
    sal_rt_has_arith_error: () => arithErr ? 1n : 0n,
    sal_rt_live_allocations: () => BigInt(decs.size),
    sal_rt_dec_from_int: (v) => alloc([v, 0]),
    sal_rt_dec_from_u64: (v) => alloc([BigInt.asUintN(64, v), 0]),
    sal_rt_dec_from_scaled: (m, s) => (s < 0n || 28n < s || m < -MAX_COEFF || MAX_COEFF < m) ? alloc(null) : alloc([m, Number(s)]),
    sal_rt_dec_from_f64: (x) => alloc(parseF64(x)),
    sal_rt_dec_add: (a, b) => {
      const da = decs.get(a), db = decs.get(b);
      if (!da || !db) return alloc(null);
      const s = Math.max(da[1], db[1]);
      return alloc(norm(da[0] * (10n ** BigInt(s - da[1])) + db[0] * (10n ** BigInt(s - db[1])), s));
    },
    sal_rt_dec_sub: (a, b) => {
      const da = decs.get(a), db = decs.get(b);
      if (!da || !db) return alloc(null);
      const s = Math.max(da[1], db[1]);
      return alloc(norm(da[0] * (10n ** BigInt(s - da[1])) - db[0] * (10n ** BigInt(s - db[1])), s));
    },
    sal_rt_dec_mul: (a, b) => {
      const da = decs.get(a), db = decs.get(b);
      return (!da || !db) ? alloc(null) : alloc(norm(da[0] * db[0], da[1] + db[1]));
    },
    sal_rt_dec_neg: (a) => { const da = decs.get(a); return da ? alloc([-da[0], da[1]]) : alloc(null); },
    sal_rt_dec_eq: (a, b) => { const da = decs.get(a), db = decs.get(b); return (da && db && cmpVal(da, db) === 0n) ? 1n : 0n; },
    sal_rt_dec_lt: (a, b) => { const da = decs.get(a), db = decs.get(b); return (da && db && cmpVal(da, db) === -1n) ? 1n : 0n; },
    sal_rt_dec_cmp: (a, b) => { const da = decs.get(a), db = decs.get(b); return (da && db) ? cmpVal(da, db) : -2n; },
    sal_rt_dec_hash: (acc, h) => { const d = decs.get(h); if (!d) arithErr = true; return salHostDecHash(acc, d || [0n, 0]); },
    sal_rt_dec_mantissa: (h) => {
      const d = decs.get(h);
      if (!d || d[0] < I64_MIN || I64_MAX < d[0]) { arithErr = true; return 0n; }
      return d[0];
    },
    sal_rt_dec_scale: (h) => { const d = decs.get(h); return d ? BigInt(d[1]) : 0n; },
    sal_rt_dec_to_int: (h) => {
      const d = decs.get(h);
      if (!d) { arithErr = true; return 0n; }
      const q = d[0] / (10n ** BigInt(d[1]));
      if (q < I64_MIN || I64_MAX < q) { arithErr = true; return 0n; }
      return q;
    },
    sal_rt_dec_to_u64: (h) => {
      const d = decs.get(h);
      if (!d) { arithErr = true; return 0n; }
      const q = d[0] / (10n ** BigInt(d[1]));
      if (q < 0n || U64_MAX < q) { arithErr = true; return 0n; }
      return BigInt.asIntN(64, q);
    },
    sal_rt_dec_to_f64: (h) => { const d = decs.get(h); return d ? Number(fmtDec(d)) : 0.0; },
    sal_rt_dec_drop: (h) => decs.delete(h) ? 1n : 0n,
    sal_rt_dec_mark: () => BigInt(handles.length),
    sal_rt_dec_keep: (h) => { if (0n < h) keepSet.add(h); return 0n; },
    sal_rt_dec_release_from: (mark, keep) => {
      const k = new Set(keepSet); keepSet.clear();
      if (0n < keep) k.add(keep);
      const start = Number(mark);
      if (start < 0 || handles.length <= start) return 0n;
      const drained = handles.splice(start);
      let freed = 0n;
      for (const id of drained) {
        if (k.delete(id)) handles.push(id);
        else if (decs.delete(id)) freed++;
      }
      return freed;
    },
  };
  return {
    env,
    mark: () => env.sal_rt_dec_mark(),
    releaseFrom: (m) => env.sal_rt_dec_release_from(m, -1n),
    clearError: () => { arithErr = false; },
    liveAllocations: () => decs.size,
    reset: () => { nextId = 1n; arithErr = false; decs.clear(); handles.length = 0; keepSet.clear(); },
  };
}
"#;

pub fn render_es_bridge(exports: &[ExportSig<'_>], has_imports: bool) -> String {
    let mut out = String::from("// Generated by SAL WebAssembly 1.0 backend (ES2022)\n");
    if has_imports {
        out.push_str(JS_DEC_HASH_HOST);
        out.push_str(JS_DECIMAL_HOST);
        out.push_str(
            "export async function instantiateSal(wasmBytes, imports = {}) {\n  \
             const bytes = wasmBytes instanceof ArrayBuffer ? new Uint8Array(wasmBytes) : wasmBytes;\n  \
             const host = createDecimalHost();\n  \
             const merged = { ...imports, env: { ...host.env, ...(imports.env || {}) } };\n  \
             const { instance } = await WebAssembly.instantiate(bytes, merged);\n  \
             const { exports } = instance;\n  \
             const callGuarded = (fn, ...a) => {\n    \
               const m = host.mark(), sp = exports.__sal_sp_get(); host.clearError();\n    \
               try { return fn(...a); } catch (err) { exports.__sal_sp_set(sp); host.releaseFrom(m); host.clearError(); throw err; }\n  \
             };\n  \
             return {\n    \
             memory: exports.memory,\n    \
             liveAllocations: host.liveAllocations,\n    \
             resetRuntime: host.reset,\n",
        );
    } else {
        out.push_str(
            "export async function instantiateSal(wasmBytes) {\n  \
             const bytes = wasmBytes instanceof ArrayBuffer ? new Uint8Array(wasmBytes) : wasmBytes;\n  \
             const { instance } = await WebAssembly.instantiate(bytes, {});\n  \
             const { exports } = instance;\n  \
             const callGuarded = (fn, ...a) => {\n    \
               const sp = exports.__sal_sp_get();\n    \
               try { return fn(...a); } catch (err) { exports.__sal_sp_set(sp); throw err; }\n  \
             };\n  \
             return {\n    \
             memory: exports.memory,\n",
        );
    }
    for sig in exports {
        let name = sig.name;
        // Namespaced exports (`bank::open`) are not JS identifiers: quote them.
        let (access, key) = if name.contains("::") {
            (format!("exports[{name:?}]"), format!("{name:?}"))
        } else {
            (format!("exports.{name}"), name.to_string())
        };
        let mut arg_names = Vec::with_capacity(sig.params.len() + 1);
        let mut call_args = Vec::with_capacity(sig.params.len() + 1);
        // Positional JS names: SAL parameters may be JS reserved words (`class`) or `sret`.
        for (i, &(_, vty)) in sig.params.iter().enumerate() {
            let p = format!("p{i}");
            call_args.push(match vty {
                ValType::I64 => format!("BigInt({p})"),
                ValType::I32 | ValType::F32 | ValType::F64 => format!("Number({p})"),
            });
            arg_names.push(p);
        }
        if sig.sret {
            arg_names.push("__sret".to_string());
            call_args.push("Number(__sret)".to_string());
        }
        let body = if call_args.is_empty() {
            format!("callGuarded({access})")
        } else {
            format!("callGuarded({access}, {})", call_args.join(", "))
        };
        let _ = writeln!(out, "    {key}: ({}) => {body},", arg_names.join(", "));
    }
    out.push_str("  };\n}\n");
    out
}
