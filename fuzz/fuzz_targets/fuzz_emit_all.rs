#![no_main]

use libfuzzer_sys::fuzz_target;
use sal_codegen::{EmitTarget, emit_module};
use sal_core::{check_module, parse_module};

const TARGETS: [EmitTarget; 7] = [
    EmitTarget::C,
    EmitTarget::Rust,
    EmitTarget::Js,
    EmitTarget::Swift,
    EmitTarget::Kotlin,
    EmitTarget::St,
    EmitTarget::Wgsl,
];

fuzz_target!(|data: &[u8]| {
    let Ok(src) = std::str::from_utf8(data) else {
        return;
    };
    let Ok(module) = parse_module(src) else {
        return;
    };
    if check_module(&module).is_ok() {
        for target in TARGETS {
            let _ = emit_module(&module, target);
        }
    }
});
