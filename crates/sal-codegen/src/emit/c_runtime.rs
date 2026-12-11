use sal_core::numeric::IntWidth;
use std::collections::BTreeSet;
use std::fmt::Write as _;

#[derive(Default)]
pub struct CUses {
    pub arith_widths: BTreeSet<IntWidth>,
    pub int_casts: BTreeSet<(IntWidth, IntWidth)>,
    pub float_to_int: BTreeSet<(bool, IntWidth)>,
    pub uses_decimal: bool,
    pub uses_dec_from_f64: bool,
    pub uses_abort: bool,
    pub uses_memcpy: bool,
    pub fault_flag: bool,
    /// Phase 1.1.1 shift / rotate / index / assert helpers, emitted verbatim.
    pub p111_helpers: BTreeSet<String>,
    /// `Slice<T>` view typedefs, which the `--header` output needs as well.
    pub slice_typedefs: BTreeSet<String>,
}

fn c_needs_stdlib(uses: &CUses) -> bool {
    !uses.fault_flag
        && (uses.uses_abort
            || !uses.arith_widths.is_empty()
            || !uses.int_casts.is_empty()
            || !uses.float_to_int.is_empty()
            || uses.uses_decimal)
}

pub fn c_width_suffix(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "i8",
        IntWidth::Int16 => "i16",
        IntWidth::Int32 => "i32",
        IntWidth::Int64 => "i64",
        IntWidth::UInt8 => "u8",
        IntWidth::UInt16 => "u16",
        IntWidth::UInt32 => "u32",
        IntWidth::UInt64 => "u64",
    }
}

pub fn c_width_type(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "int8_t",
        IntWidth::Int16 => "int16_t",
        IntWidth::Int32 => "int32_t",
        IntWidth::Int64 => "int64_t",
        IntWidth::UInt8 => "uint8_t",
        IntWidth::UInt16 => "uint16_t",
        IntWidth::UInt32 => "uint32_t",
        IntWidth::UInt64 => "uint64_t",
    }
}

fn c_width_bounds(w: IntWidth) -> (&'static str, &'static str) {
    match w {
        IntWidth::Int8 => ("INT8_MIN", "INT8_MAX"),
        IntWidth::Int16 => ("INT16_MIN", "INT16_MAX"),
        IntWidth::Int32 => ("INT32_MIN", "INT32_MAX"),
        IntWidth::Int64 => ("INT64_MIN", "INT64_MAX"),
        IntWidth::UInt8 => ("0", "UINT8_MAX"),
        IntWidth::UInt16 => ("0", "UINT16_MAX"),
        IntWidth::UInt32 => ("0", "UINT32_MAX"),
        IntWidth::UInt64 => ("0", "UINT64_MAX"),
    }
}

fn emit_c_arith_width(out: &mut String, w: IntWidth, fault_flag: bool) {
    let s = c_width_suffix(w);
    let t = c_width_type(w);
    let (lo, hi) = c_width_bounds(w);
    let (ov, dz) = if fault_flag {
        (
            "{ sal_fault = 1; sal_fault_code = 1; return 0; }",
            "{ sal_fault = 1; sal_fault_code = 2; return 0; }",
        )
    } else {
        ("abort();", "abort();")
    };
    let _ = writeln!(
        out,
        "#if defined(__GNUC__) || defined(__clang__)\n\
         static inline {t} sal_add_{s}({t} a, {t} b) {{ {t} r; if (__builtin_add_overflow(a, b, &r)) {ov} return r; }}\n\
         static inline {t} sal_sub_{s}({t} a, {t} b) {{ {t} r; if (__builtin_sub_overflow(a, b, &r)) {ov} return r; }}\n\
         static inline {t} sal_mul_{s}({t} a, {t} b) {{ {t} r; if (__builtin_mul_overflow(a, b, &r)) {ov} return r; }}\n\
         #else"
    );
    match w {
        IntWidth::Int8 | IntWidth::Int16 | IntWidth::Int32 => {
            let _ = writeln!(
                out,
                "static inline {t} sal_add_{s}({t} a, {t} b) {{ int64_t r = (int64_t)a + (int64_t)b; if (r < {lo} || r > {hi}) {ov} return ({t})r; }}\n\
                 static inline {t} sal_sub_{s}({t} a, {t} b) {{ int64_t r = (int64_t)a - (int64_t)b; if (r < {lo} || r > {hi}) {ov} return ({t})r; }}\n\
                 static inline {t} sal_mul_{s}({t} a, {t} b) {{ int64_t r = (int64_t)a * (int64_t)b; if (r < {lo} || r > {hi}) {ov} return ({t})r; }}\n\
                 #endif\n\
                 static inline {t} sal_div_{s}({t} a, {t} b) {{ if (b == 0) {dz} if (a == {lo} && b == -1) {ov} return ({t})((int64_t)a / (int64_t)b); }}\n\
                 static inline {t} sal_rem_{s}({t} a, {t} b) {{ if (b == 0) {dz} if (a == {lo} && b == -1) {ov} return ({t})((int64_t)a % (int64_t)b); }}\n\
                 static inline {t} sal_neg_{s}({t} a) {{ if (a == {lo}) {ov} return ({t})(-(int64_t)a); }}"
            );
        }
        IntWidth::Int64 => {
            let _ = writeln!(
                out,
                "static inline int64_t sal_add_i64(int64_t a, int64_t b) {{ if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {ov} return a + b; }}\n\
                 static inline int64_t sal_sub_i64(int64_t a, int64_t b) {{ if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {ov} return a - b; }}\n\
                 static inline int64_t sal_mul_i64(int64_t a, int64_t b) {{ if (a > 0) {{ if (b > 0) {{ if (a > INT64_MAX / b) {ov} }} else if (b < 0) {{ if (b < INT64_MIN / a) {ov} }} }} else if (a < 0) {{ if (b > 0) {{ if (a < INT64_MIN / b) {ov} }} else if (b < 0) {{ if (a < INT64_MAX / b) {ov} }} }} return a * b; }}\n\
                 #endif\n\
                 static inline int64_t sal_div_i64(int64_t a, int64_t b) {{ if (b == 0) {dz} if (a == INT64_MIN && b == -1) {ov} return a / b; }}\n\
                 static inline int64_t sal_rem_i64(int64_t a, int64_t b) {{ if (b == 0) {dz} if (a == INT64_MIN && b == -1) {ov} return a % b; }}\n\
                 static inline int64_t sal_neg_i64(int64_t a) {{ if (a == INT64_MIN) {ov} return -a; }}"
            );
        }
        IntWidth::UInt8 | IntWidth::UInt16 | IntWidth::UInt32 => {
            let _ = writeln!(
                out,
                "static inline {t} sal_add_{s}({t} a, {t} b) {{ uint64_t r = (uint64_t)a + (uint64_t)b; if (r > {hi}) {ov} return ({t})r; }}\n\
                 static inline {t} sal_sub_{s}({t} a, {t} b) {{ if (a < b) {ov} return ({t})(a - b); }}\n\
                 static inline {t} sal_mul_{s}({t} a, {t} b) {{ uint64_t r = (uint64_t)a * (uint64_t)b; if (r > {hi}) {ov} return ({t})r; }}\n\
                 #endif\n\
                 static inline {t} sal_div_{s}({t} a, {t} b) {{ if (b == 0) {dz} return ({t})(a / b); }}\n\
                 static inline {t} sal_rem_{s}({t} a, {t} b) {{ if (b == 0) {dz} return ({t})(a % b); }}\n\
                 static inline {t} sal_neg_{s}({t} a) {{ if (a != 0) {ov} return 0; }}"
            );
        }
        IntWidth::UInt64 => {
            let _ = writeln!(
                out,
                "static inline uint64_t sal_add_u64(uint64_t a, uint64_t b) {{ if (a > UINT64_MAX - b) {ov} return a + b; }}\n\
                 static inline uint64_t sal_sub_u64(uint64_t a, uint64_t b) {{ if (a < b) {ov} return a - b; }}\n\
                 static inline uint64_t sal_mul_u64(uint64_t a, uint64_t b) {{ if (b != 0 && a > UINT64_MAX / b) {ov} return a * b; }}\n\
                 #endif\n\
                 static inline uint64_t sal_div_u64(uint64_t a, uint64_t b) {{ if (b == 0) {dz} return a / b; }}\n\
                 static inline uint64_t sal_rem_u64(uint64_t a, uint64_t b) {{ if (b == 0) {dz} return a % b; }}\n\
                 static inline uint64_t sal_neg_u64(uint64_t a) {{ if (a != 0) {ov} return 0; }}"
            );
        }
    }
}

fn emit_c_int_cast_helper(out: &mut String, src: IntWidth, dst: IntWidth, fault_flag: bool) {
    let ss = c_width_suffix(src);
    let ds = c_width_suffix(dst);
    let st = c_width_type(src);
    let dt = c_width_type(dst);
    let (dlo, dhi) = c_width_bounds(dst);
    let trap = if fault_flag {
        "{ sal_fault = 1; sal_fault_code = 3; return 0; }"
    } else {
        "abort();"
    };
    let check = match (src.is_signed(), dst.is_signed()) {
        (true, true) => format!("if (x < ({st}){dlo} || x > ({st}){dhi}) {trap}"),
        (false, _) => format!("if (x > ({st}){dhi}) {trap}"),
        (true, false) if dst.max_val() < src.max_val() => {
            format!("if (x < 0 || x > ({st}){dhi}) {trap}")
        }
        (true, false) => format!("if (x < 0) {trap}"),
    };
    let _ = writeln!(
        out,
        "static inline {dt} sal_cast_{ss}_{ds}({st} x) {{ {check} return ({dt})x; }}"
    );
}

fn emit_c_float_to_int_helper(out: &mut String, is_f32: bool, dst: IntWidth, fault_flag: bool) {
    let ftag = if is_f32 { "f32" } else { "f64" };
    let ft = if is_f32 { "float" } else { "double" };
    let ds = c_width_suffix(dst);
    let dt = c_width_type(dst);
    let trap = if fault_flag {
        "{ sal_fault = 1; sal_fault_code = 3; return 0; }"
    } else {
        "abort();"
    };
    let cond = match (is_f32, dst) {
        (false, IntWidth::Int8) => "x > -129.0 && x < 128.0",
        (false, IntWidth::Int16) => "x > -32769.0 && x < 32768.0",
        (false, IntWidth::Int32) => "x > -2147483649.0 && x < 2147483648.0",
        (false, IntWidth::Int64) => "x >= -0x1p63 && x < 0x1p63",
        (false, IntWidth::UInt8) => "x > -1.0 && x < 256.0",
        (false, IntWidth::UInt16) => "x > -1.0 && x < 65536.0",
        (false, IntWidth::UInt32) => "x > -1.0 && x < 4294967296.0",
        (false, IntWidth::UInt64) => "x > -1.0 && x < 0x1p64",
        (true, IntWidth::Int8) => "x > -129.0f && x < 128.0f",
        (true, IntWidth::Int16) => "x > -32769.0f && x < 32768.0f",
        (true, IntWidth::Int32) => "x >= -0x1p31f && x < 0x1p31f",
        (true, IntWidth::Int64) => "x >= -0x1p63f && x < 0x1p63f",
        (true, IntWidth::UInt8) => "x > -1.0f && x < 256.0f",
        (true, IntWidth::UInt16) => "x > -1.0f && x < 65536.0f",
        (true, IntWidth::UInt32) => "x > -1.0f && x < 0x1p32f",
        (true, IntWidth::UInt64) => "x > -1.0f && x < 0x1p64f",
    };
    let _ = writeln!(
        out,
        "static inline {dt} sal_{ftag}_to_{ds}({ft} x) {{ if (!({cond})) {trap} return ({dt})x; }}"
    );
}

const C_DEC_U256: &str = r#"__extension__ typedef __int128 sal_i128;
__extension__ typedef unsigned __int128 sal_u128;
typedef struct { sal_i128 mantissa; uint8_t scale; } SalDecimal;
typedef struct { uint64_t w[4]; } SalU256;

static inline sal_u128 sal_dec_abs(sal_i128 m) {
    return m < 0 ? (sal_u128)(-(m + 1)) + 1U : (sal_u128)m;
}
static inline SalU256 sal_u256_from_u128(sal_u128 v) {
    return (SalU256){ { (uint64_t)v, (uint64_t)(v >> 64), 0ULL, 0ULL } };
}
static inline int sal_u256_cmp(SalU256 a, SalU256 b) {
    for (int i = 3; i >= 0; i--) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}
static inline SalU256 sal_u256_add(SalU256 a, SalU256 b) {
    SalU256 r = { { 0, 0, 0, 0 } }; sal_u128 c = 0;
    for (int i = 0; i < 4; i++) { sal_u128 s = (sal_u128)a.w[i] + b.w[i] + c; r.w[i] = (uint64_t)s; c = s >> 64; }
    return r;
}
static inline SalU256 sal_u256_sub(SalU256 a, SalU256 b) {
    SalU256 r = { { 0, 0, 0, 0 } }; sal_u128 br = 0;
    for (int i = 0; i < 4; i++) {
        sal_u128 av = a.w[i], bv = (sal_u128)b.w[i] + br;
        if (av >= bv) { r.w[i] = (uint64_t)(av - bv); br = 0; }
        else { r.w[i] = (uint64_t)(((sal_u128)1U << 64) + av - bv); br = 1; }
    }
    return r;
}
static inline SalU256 sal_u256_mul_u64(SalU256 a, uint64_t rhs) {
    SalU256 r = { { 0, 0, 0, 0 } }; sal_u128 c = 0;
    for (int i = 0; i < 4; i++) { sal_u128 p = (sal_u128)a.w[i] * rhs + c; r.w[i] = (uint64_t)p; c = p >> 64; }
    return r;
}
static inline SalU256 sal_u256_mul_u128(sal_u128 a, sal_u128 b) {
    uint64_t al = (uint64_t)a, ah = (uint64_t)(a >> 64), bl = (uint64_t)b, bh = (uint64_t)(b >> 64);
    sal_u128 p00 = (sal_u128)al * bl, p01 = (sal_u128)al * bh, p10 = (sal_u128)ah * bl, p11 = (sal_u128)ah * bh;
    sal_u128 m1 = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    sal_u128 m2 = (m1 >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
    return (SalU256){ { (uint64_t)p00, (uint64_t)m1, (uint64_t)m2, (uint64_t)((m2 >> 64) + (p11 >> 64)) } };
}
static inline SalU256 sal_u256_mul_pow10(SalU256 v, uint32_t exp) {
    while (exp >= 18U) { v = sal_u256_mul_u64(v, 1000000000000000000ULL); exp -= 18U; }
    uint64_t p = 1ULL;
    while (exp > 0U) { p *= 10ULL; exp--; }
    return p > 1ULL ? sal_u256_mul_u64(v, p) : v;
}
static inline SalU256 sal_u256_div_rem_10(SalU256 v, uint64_t *rem_out) {
    SalU256 r = { { 0, 0, 0, 0 } }; sal_u128 rem = 0;
    for (int i = 3; i >= 0; i--) { sal_u128 cur = (rem << 64) | v.w[i]; r.w[i] = (uint64_t)(cur / 10U); rem = cur % 10U; }
    *rem_out = (uint64_t)rem;
    return r;
}
"#;

const C_DEC_OPS: &str = r#"static inline SalDecimal sal_dec_mk_wide(bool neg, SalU256 mag, uint32_t scale) {
    if ((mag.w[0] | mag.w[1] | mag.w[2] | mag.w[3]) == 0ULL) return (SalDecimal){ 0, 0 };
    while (scale > 0U) {
        uint64_t rem = 0; SalU256 q = sal_u256_div_rem_10(mag, &rem);
        if (rem != 0ULL) break;
        mag = q; scale--;
    }
    if (scale > 28U || mag.w[2] != 0ULL || mag.w[3] != 0ULL) SAL_DEC_TRAP(1);
    sal_u128 m = ((sal_u128)mag.w[1] << 64) | (sal_u128)mag.w[0];
    sal_u128 max_c = ((sal_u128)542101086242752ULL << 64) | 4003012203950112767ULL;
    if (m > max_c) SAL_DEC_TRAP(1);
    return (SalDecimal){ neg ? -(sal_i128)m : (sal_i128)m, (uint8_t)scale };
}
static inline SalDecimal sal_dec_lit(bool neg, uint64_t hi, uint64_t lo, uint8_t scale) {
    sal_u128 m = ((sal_u128)hi << 64) | (sal_u128)lo;
    return (SalDecimal){ neg ? -(sal_i128)m : (sal_i128)m, scale };
}
static inline SalDecimal sal_dec_from_i64(int64_t v) { return (SalDecimal){ (sal_i128)v, 0 }; }
static inline SalDecimal sal_dec_from_u64(uint64_t v) { return (SalDecimal){ (sal_i128)v, 0 }; }
static inline SalDecimal sal_dec_from_scaled(int64_t m, int64_t s) {
    if (s < 0 || s > 28) SAL_DEC_TRAP(3);
    return (SalDecimal){ (sal_i128)m, (uint8_t)s };
}
static inline SalDecimal sal_dec_neg(SalDecimal a) { return (SalDecimal){ -a.mantissa, a.scale }; }
static inline SalDecimal sal_dec_add(SalDecimal a, SalDecimal b) {
    uint8_t ts = a.scale > b.scale ? a.scale : b.scale;
    SalU256 am = sal_u256_mul_pow10(sal_u256_from_u128(sal_dec_abs(a.mantissa)), (uint32_t)(ts - a.scale));
    SalU256 bm = sal_u256_mul_pow10(sal_u256_from_u128(sal_dec_abs(b.mantissa)), (uint32_t)(ts - b.scale));
    bool an = a.mantissa < 0, bn = b.mantissa < 0;
    if (an == bn) return sal_dec_mk_wide(an, sal_u256_add(am, bm), (uint32_t)ts);
    int c = sal_u256_cmp(am, bm);
    if (c == 0) return (SalDecimal){ 0, 0 };
    return c > 0 ? sal_dec_mk_wide(an, sal_u256_sub(am, bm), (uint32_t)ts) : sal_dec_mk_wide(bn, sal_u256_sub(bm, am), (uint32_t)ts);
}
static inline SalDecimal sal_dec_sub(SalDecimal a, SalDecimal b) { return sal_dec_add(a, sal_dec_neg(b)); }
static inline SalDecimal sal_dec_mul(SalDecimal a, SalDecimal b) {
    SalU256 m = sal_u256_mul_u128(sal_dec_abs(a.mantissa), sal_dec_abs(b.mantissa));
    return sal_dec_mk_wide((a.mantissa < 0) != (b.mantissa < 0), m, (uint32_t)a.scale + (uint32_t)b.scale);
}
static inline int sal_dec_cmp(SalDecimal a, SalDecimal b) {
    if (a.mantissa == 0 && b.mantissa == 0) return 0;
    if (a.mantissa <= 0 && b.mantissa > 0) return -1;
    if (a.mantissa < 0 && b.mantissa == 0) return -1;
    if (a.mantissa >= 0 && b.mantissa < 0) return 1;
    if (a.mantissa > 0 && b.mantissa == 0) return 1;
    SalU256 am = sal_u256_mul_pow10(sal_u256_from_u128(sal_dec_abs(a.mantissa)), (uint32_t)b.scale);
    SalU256 bm = sal_u256_mul_pow10(sal_u256_from_u128(sal_dec_abs(b.mantissa)), (uint32_t)a.scale);
    int c = sal_u256_cmp(am, bm);
    return a.mantissa > 0 ? c : -c;
}
static inline bool sal_dec_eq(SalDecimal a, SalDecimal b) { return sal_dec_cmp(a, b) == 0; }
static inline int64_t sal_dec_mantissa(SalDecimal d) {
    if (d.mantissa < (sal_i128)INT64_MIN || d.mantissa > (sal_i128)INT64_MAX) SAL_INT_TRAP(3);
    return (int64_t)d.mantissa;
}
static inline int64_t sal_dec_scale(SalDecimal d) { return (int64_t)d.scale; }
static inline sal_i128 sal_dec_trunc(SalDecimal d) {
    sal_i128 v = d.mantissa;
    for (uint8_t i = 0; i < d.scale; i++) v /= 10;
    return v;
}
static inline int64_t sal_dec_to_i64(SalDecimal d) {
    sal_i128 v = sal_dec_trunc(d);
    if (v < (sal_i128)INT64_MIN || v > (sal_i128)INT64_MAX) SAL_INT_TRAP(3);
    return (int64_t)v;
}
static inline uint64_t sal_dec_to_u64(SalDecimal d) {
    sal_i128 v = sal_dec_trunc(d);
    if (v < 0 || v > (sal_i128)UINT64_MAX) SAL_INT_TRAP(3);
    return (uint64_t)v;
}
static inline double sal_dec_to_f64(SalDecimal d) {
    double v = (double)d.mantissa;
    for (uint8_t i = 0; i < d.scale; i++) v /= 10.0;
    return v;
}
"#;

const C_DEC_FROM_F64: &str = r#"static inline SalDecimal sal_dec_from_f64(double v) {
    if (!(v == v) || !((v - v) == 0.0)) SAL_DEC_TRAP(3);
    char buf[64];
    int n = snprintf(buf, sizeof(buf), "%.17g", v);
    if (n <= 0 || n >= (int)sizeof(buf)) SAL_DEC_TRAP(3);
    const char *p = buf;
    bool neg = false;
    if (*p == '-') { neg = true; p++; } else if (*p == '+') { p++; }
    SalU256 mag = { { 0, 0, 0, 0 } };
    int32_t scale = 0;
    bool dot = false;
    while (*p && *p != 'e' && *p != 'E') {
        if (*p == '.') { dot = true; p++; continue; }
        if (*p < '0' || *p > '9') SAL_DEC_TRAP(3);
        mag = sal_u256_add(sal_u256_mul_u64(mag, 10ULL), sal_u256_from_u128((sal_u128)(*p - '0')));
        if (dot) scale++;
        p++;
    }
    if (*p == 'e' || *p == 'E') {
        p++;
        bool eneg = false;
        if (*p == '-') { eneg = true; p++; } else if (*p == '+') { p++; }
        int32_t ev = 0;
        while (*p >= '0' && *p <= '9') { ev = ev * 10 + (*p - '0'); p++; }
        scale += eneg ? ev : -ev;
    }
    if (scale < 0) {
        if (-scale > 38) SAL_DEC_TRAP(1);
        mag = sal_u256_mul_pow10(mag, (uint32_t)(-scale));
        scale = 0;
    }
    return sal_dec_mk_wide(neg, mag, (uint32_t)scale);
}
"#;

pub fn emit_c_preamble(out: &mut String, uses: &CUses) {
    out.push_str(
        "/* Generated by SAL Stage 0 — zero-alloc C11 (ARM64 / x86-64 / RISC-V / ESP32) */\n\
         #include <stdint.h>\n#include <stdbool.h>\n\
         #if defined(__clang__) || defined(__GNUC__)\n\
         #pragma GCC diagnostic ignored \"-Wtautological-compare\"\n\
#pragma GCC diagnostic ignored \"-Wunused-function\"\n\
         #endif\n\
         #if defined(__clang__)\n\
         #pragma clang diagnostic ignored \"-Wself-assign\"\n\
         #endif\n\
         #if defined(__GNUC__) && !defined(__clang__)\n\
         #pragma GCC diagnostic ignored \"-Wmaybe-uninitialized\"\n\
         #endif\n",
    );
    if c_needs_stdlib(uses) {
        out.push_str("#include <stdlib.h>\n");
    }
    if uses.uses_memcpy {
        out.push_str("#include <string.h>\n");
    }
    if uses.uses_dec_from_f64 {
        out.push_str("#include <stdio.h>\n");
    }
    out.push('\n');
    if uses.fault_flag {
        out.push_str("int sal_fault = 0;\nint sal_fault_code = 0;\n\n");
    }
    for &w in &uses.arith_widths {
        emit_c_arith_width(out, w, uses.fault_flag);
    }
    for &(src, dst) in &uses.int_casts {
        emit_c_int_cast_helper(out, src, dst, uses.fault_flag);
    }
    for &(is_f32, dst) in &uses.float_to_int {
        emit_c_float_to_int_helper(out, is_f32, dst, uses.fault_flag);
    }
    for typedef in &uses.slice_typedefs {
        out.push_str(typedef);
        out.push('\n');
    }
    for helper in &uses.p111_helpers {
        out.push_str(helper);
        out.push('\n');
    }
    if uses.uses_decimal {
        if uses.fault_flag {
            out.push_str(
                "#define SAL_DEC_TRAP(code) do { sal_fault = 1; sal_fault_code = (code); return (SalDecimal){ 0, 0 }; } while (0)\n\
                 #define SAL_INT_TRAP(code) do { sal_fault = 1; sal_fault_code = (code); return 0; } while (0)\n",
            );
        } else {
            out.push_str("#define SAL_DEC_TRAP(code) abort()\n#define SAL_INT_TRAP(code) abort()\n");
        }
        out.push_str(C_DEC_U256);
        out.push_str(C_DEC_OPS);
        if uses.uses_dec_from_f64 {
            out.push_str(C_DEC_FROM_F64);
        }
    }
    if c_needs_stdlib(uses) || uses.fault_flag {
        out.push('\n');
    }
}
