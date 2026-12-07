#![forbid(unsafe_code)]
//! Standalone WGSL compute execution harness (`wgpu` + Mesa LavaPipe / Metal / Vulkan) for SAL.

use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::mpsc;

struct Args {
    shader_path: PathBuf,
    entry: Option<String>,
    expect_i32: Option<i32>,
    show_version: bool,
}

fn parse_args() -> Result<Args, String> {
    let mut it = env::args().skip(1);
    let (mut shader_path, mut entry, mut expect_i32) = (None, None, None);
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--version" | "-V" => return Ok(Args { shader_path: PathBuf::new(), entry: None, expect_i32: None, show_version: true }),
            "--entry" => entry = Some(it.next().ok_or_else(|| "missing value after --entry".to_string())?),
            "--expect-i32" => {
                let raw = it.next().ok_or_else(|| "missing value after --expect-i32".to_string())?;
                expect_i32 = Some(raw.parse::<i32>().map_err(|e| format!("invalid --expect-i32 `{raw}`: {e}"))?);
            }
            other if other.starts_with('-') => return Err(format!("unknown flag `{other}`")),
            path if shader_path.is_none() => shader_path = Some(PathBuf::from(path)),
            extra => return Err(format!("unexpected positional argument `{extra}`")),
        }
    }
    let Some(path) = shader_path else {
        return Err("usage: sal-wgsl-runner <shader.wgsl> [--entry <fn_name>] [--expect-i32 <n>]".to_string());
    };
    Ok(Args { shader_path: path, entry, expect_i32, show_version: false })
}

fn split_params(params: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0usize, 0usize);
    for (idx, ch) in params.char_indices() {
        match ch {
            '<' | '(' => depth += 1,
            '>' | ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let seg = params[start..idx].trim();
                if !seg.is_empty() { out.push(seg); }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = params[start..].trim();
    if !tail.is_empty() { out.push(tail); }
    out
}

fn find_entry_sig(src: &str, wanted: Option<&str>) -> Result<(String, String, bool), String> {
    let mut candidates: Vec<(String, String, bool)> = Vec::new();
    for line in src.lines() {
        let trimmed = line.trim();
        let Some(rest) = trimmed.strip_prefix("fn ") else { continue };
        let Some(open) = rest.find('(') else { continue };
        let name = rest[..open].trim();
        let after_open = &rest[open + 1..];
        let Some(close) = after_open.rfind(')') else { continue };
        let params = after_open[..close].trim().to_string();
        let tail = after_open[close + 1..].trim();
        let has_ret = tail.starts_with("->");
        if wanted == Some(name) {
            return Ok((name.to_string(), params, has_ret));
        }
        if !name.starts_with("sal_") {
            candidates.push((name.to_string(), params, has_ret));
        }
    }
    if let Some(w) = wanted {
        return Err(format!("entry function `{w}` not found in WGSL shader"));
    }
    for pref in ["entry", "kernelEval"] {
        if let Some(found) = candidates.iter().find(|(n, _, _)| n == pref) {
            return Ok(found.clone());
        }
    }
    candidates.pop().ok_or_else(|| "no callable entry function found in WGSL shader".to_string())
}

fn wrap_shader(src: &str, wanted_entry: Option<&str>) -> Result<String, String> {
    if src.contains("fn sal_runner_main") {
        return Ok(src.to_string());
    }
    let (name, params_str, has_ret) = find_entry_sig(src, wanted_entry)?;
    let mut decls = String::new();
    let mut call_args = Vec::new();
    for (idx, param) in split_params(&params_str).into_iter().enumerate() {
        let Some((_, raw_ty)) = param.split_once(':') else {
            return Err(format!("malformed WGSL parameter `{param}` in `{name}`"));
        };
        let ty = raw_ty.trim();
        if let Some(inner) = ty.strip_prefix("ptr<function,").and_then(|s| s.strip_suffix('>')) {
            let inner = inner.trim();
            let _ = writeln!(decls, "    var sal_arg{idx}: {inner} = {inner}();");
            call_args.push(format!("&sal_arg{idx}"));
        } else {
            let _ = writeln!(decls, "    var sal_arg{idx}: {ty} = {ty}();");
            call_args.push(format!("sal_arg{idx}"));
        }
    }
    let fault_expr = if src.contains("var<private> sal_fault") { "i32(sal_fault)" } else { "0" };
    let call_line = if has_ret {
        format!("    let sal_runner_res: i32 = i32({name}({}));", call_args.join(", "))
    } else {
        format!("    {name}({});\n    let sal_runner_res: i32 = 0;", call_args.join(", "))
    };
    Ok(format!(
        "{src}\n@group(0) @binding(0) var<storage, read_write> sal_runner_out: array<i32, 2>;\n\n\
         @compute @workgroup_size(1)\n\
         fn sal_runner_main() {{\n\
         {decls}{call_line}\n\
             sal_runner_out[0] = sal_runner_res;\n\
             sal_runner_out[1] = {fault_expr};\n\
         }}\n"
    ))
}

async fn request_adapter(instance: &wgpu::Instance) -> Option<wgpu::Adapter> {
    for fallback in [false, true] {
        let opts = wgpu::RequestAdapterOptions {
            power_preference: wgpu::PowerPreference::default(),
            compatible_surface: None,
            force_fallback_adapter: fallback,
        };
        if let Some(a) = instance.request_adapter(&opts).await {
            return Some(a);
        }
    }
    None
}

async fn run_shader(wgsl: &str) -> Result<(i32, i32), String> {
    let instance = wgpu::Instance::new(&wgpu::InstanceDescriptor {
        backends: wgpu::Backends::all(), ..Default::default()
    });
    let adapter = request_adapter(&instance)
        .await
        .ok_or_else(|| "no wgpu GPU or software (LavaPipe) adapter available".to_string())?;
    let (device, queue) = adapter
        .request_device(&wgpu::DeviceDescriptor {
            label: Some("sal-wgsl-runner"),
            required_features: wgpu::Features::empty(),
            required_limits: wgpu::Limits::downlevel_defaults(),
            memory_hints: wgpu::MemoryHints::default(),
        }, None)
        .await
        .map_err(|e| format!("wgpu request_device failed: {e}"))?;

    device.push_error_scope(wgpu::ErrorFilter::Validation);
    let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
        label: Some("sal-shader"),
        source: wgpu::ShaderSource::Wgsl(wgsl.into()),
    });
    let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
        label: Some("sal-compute"),
        layout: None,
        module: &module,
        entry_point: Some("sal_runner_main"),
        compilation_options: wgpu::PipelineCompilationOptions::default(),
        cache: None,
    });
    if let Some(err) = device.pop_error_scope().await {
        return Err(format!("WGSL validation/pipeline error: {err}"));
    }

    let out_size = 8u64;
    let storage = device.create_buffer(&wgpu::BufferDescriptor {
        label: Some("sal-out-storage"), size: out_size,
        usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC, mapped_at_creation: false,
    });
    let readback = device.create_buffer(&wgpu::BufferDescriptor {
        label: Some("sal-out-readback"), size: out_size,
        usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST, mapped_at_creation: false,
    });
    let bind_group = device.create_bind_group(&wgpu::BindGroupDescriptor {
        label: Some("sal-bind-group"),
        layout: &pipeline.get_bind_group_layout(0),
        entries: &[wgpu::BindGroupEntry { binding: 0, resource: storage.as_entire_binding() }],
    });
    let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor { label: Some("sal-enc") });
    {
        let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
            label: Some("sal-pass"), timestamp_writes: None,
        });
        pass.set_pipeline(&pipeline);
        pass.set_bind_group(0, &bind_group, &[]);
        pass.dispatch_workgroups(1, 1, 1);
    }
    encoder.copy_buffer_to_buffer(&storage, 0, &readback, 0, out_size);
    queue.submit(Some(encoder.finish()));

    let slice = readback.slice(..);
    let (tx, rx) = mpsc::channel();
    slice.map_async(wgpu::MapMode::Read, move |res| { let _ = tx.send(res); });
    device.poll(wgpu::Maintain::Wait);
    rx.recv().map_err(|e| format!("readback channel error: {e}"))?
        .map_err(|e| format!("buffer map_async failed: {e}"))?;
    let data = slice.get_mapped_range();
    if data.len() < 8 { return Err(format!("short readback buffer: {} bytes", data.len())); }
    let val = i32::from_le_bytes([data[0], data[1], data[2], data[3]]);
    let fault = i32::from_le_bytes([data[4], data[5], data[6], data[7]]);
    drop(data);
    readback.unmap();
    Ok((val, fault))
}

fn main() -> ExitCode {
    let args = match parse_args() {
        Ok(a) => a,
        Err(msg) => { eprintln!("sal-wgsl-runner: {msg}"); return ExitCode::FAILURE; }
    };
    if args.show_version {
        println!("sal-wgsl-runner 0.1.0");
        return ExitCode::SUCCESS;
    }
    let raw = match fs::read_to_string(&args.shader_path) {
        Ok(s) => s,
        Err(e) => { eprintln!("sal-wgsl-runner: read `{}`: {e}", args.shader_path.display()); return ExitCode::FAILURE; }
    };
    let wrapped = match wrap_shader(&raw, args.entry.as_deref()) {
        Ok(w) => w,
        Err(e) => { eprintln!("sal-wgsl-runner: {e}"); return ExitCode::FAILURE; }
    };
    let (val, fault) = match pollster::block_on(run_shader(&wrapped)) {
        Ok(r) => r,
        Err(e) => { eprintln!("sal-wgsl-runner: {e}"); return ExitCode::FAILURE; }
    };
    println!("RESULT={val} FAULT={fault}");
    if fault != 0 {
        eprintln!("sal-wgsl-runner: shader faulted (FAULT={fault}, RESULT={val})");
        return ExitCode::FAILURE;
    }
    if let Some(exp) = args.expect_i32 && val != exp {
        eprintln!("sal-wgsl-runner: result mismatch: expected {exp}, got {val}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
