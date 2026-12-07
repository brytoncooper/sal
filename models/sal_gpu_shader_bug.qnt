module sal_gpu_shader_bug {
  import sal_gpu_shader_core.* from "./sal_gpu_shader"

  // Planted bug: storage buffer write skips the bounds guard for out-of-bounds indices.
  action step = stepWith(true)
}
