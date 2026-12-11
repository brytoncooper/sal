fn sal_i32_to_u32(a: i32) -> u32 {
    if (a < 0) { sal_fault = 1u; return 0u; }
    return u32(a);
}

fn sal_u32_to_i32(a: u32) -> i32 {
    if (a > 2147483647u) { sal_fault = 1u; return 0; }
    return i32(a);
}

fn sal_f32_to_i32(x: f32) -> i32 {
    let bits: u32 = bitcast<u32>(x);
    if ((bits & 0x7f800000u) == 0x7f800000u || x < -2147483648.0 || x >= 2147483648.0) { sal_fault = 1u; return 0; }
    return i32(x);
}

fn sal_f32_to_u32(x: f32) -> u32 {
    let bits: u32 = bitcast<u32>(x);
    if ((bits & 0x7f800000u) == 0x7f800000u || x <= -1.0 || x >= 4294967296.0) { sal_fault = 1u; return 0u; }
    return u32(trunc(x));
}

fn sal_count_i32(n: i32) -> u32 {
    if (n < 0i || n >= 32i) { sal_fault = 1u; return 0u; }
    return u32(n);
}

fn sal_count_u32(n: u32) -> u32 {
    if (n >= 32u) { sal_fault = 1u; return 0u; }
    return n;
}

fn sal_index_i32(i: i32, n: u32) -> u32 {
    if (i < 0i || u32(i) >= n) { sal_fault = 1u; return 0u; }
    return u32(i);
}

fn sal_index_u32(i: u32, n: u32) -> u32 {
    if (i >= n) { sal_fault = 1u; return 0u; }
    return i;
}

fn sal_rotl_i32(a: i32, n: u32) -> i32 {
    let u: u32 = bitcast<u32>(a);
    return bitcast<i32>((u << n) | (u >> ((32u - n) % 32u)));
}

fn sal_rotr_i32(a: i32, n: u32) -> i32 {
    let u: u32 = bitcast<u32>(a);
    return bitcast<i32>((u >> n) | (u << ((32u - n) % 32u)));
}

fn sal_rotl_u32(a: u32, n: u32) -> u32 {
    return (a << n) | (a >> ((32u - n) % 32u));
}

fn sal_rotr_u32(a: u32, n: u32) -> u32 {
    return (a >> n) | (a << ((32u - n) % 32u));
}
