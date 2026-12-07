#![no_main]

use libfuzzer_sys::fuzz_target;
use sal_codegen::compile_module_wasm;
use sal_core::{check_module, parse_module};

fuzz_target!(|data: &[u8]| {
    let Ok(src) = std::str::from_utf8(data) else {
        return;
    };
    let Ok(module) = parse_module(src) else {
        return;
    };
    if check_module(&module).is_ok() {
        let _ = compile_module_wasm(&module);
    }
});
