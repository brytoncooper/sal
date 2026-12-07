<div align="center">
  <a href="../README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/sal-apollo-dark.svg" />
      <source media="(prefers-color-scheme: light)" srcset="../assets/logo/sal-apollo-light.svg" />
      <img alt="SAL — Symbol-Addressed Language" src="../assets/logo/sal-apollo-dark.svg" height="52" />
    </picture>
  </a>
  <br />
  <br />
  <sub>[Home](../README.md) · [Cheat Sheet](SAL_CHEATSHEET.md) · [Spec](SPEC.md) · [Philosophy](PHILOSOPHY.md) · [Verification](FORMAL_VERIFICATION.md) · [Concurrency](CONCURRENCY.md) · [Roadmap](ROADMAP.md) · [Brand](BRAND.md)</sub>
</div>

---

# SAL UI, Graphics & Industrial HMI Architecture

This document records SAL's architectural principles for building fast, cross-platform UIs, rich animations, and zero-`eval()` industrial HMI screens without dragging HTML/CSS bloat into the language.

## 1. Core Decision: No HTML/CSS Syntax Inside SAL

- SAL stays a tiny (~18-primitive), strictly typed language. It will **not** embed HTML templates, JSX, or a full CSS cascade/specificity engine.
- Instead, SAL models UI as a tiny, typed, pure **declarative `UiNode` tree + flat `DrawCmd` buffer**, rendered by thin platform host adapters.

## 2. Pure Action-Based Architecture (Zero Closure-Borrow Hell)

Every SAL UI screen consists of pure `effects none` functions:

- `fn update(edit state: AppState, action: Action)` — deterministic state transitions
- `fn tick(edit state: AppState, dt: Millis)` — pure spring/tween animation step
- `fn view(read state: AppState) -> UiNode` — pure declarative layout tree
- `fn render_canvas(read state: AppState, read tags: TagFrame, edit draw: DrawBuf)` — zero-alloc immediate-mode graphics

Buttons and controls emit typed `choice Action` values instead of capturing mutable closures (`onClick: () => state.x++`), avoiding Rust's `Rc<RefCell<Box<dyn FnMut()>>>` pain and making every screen 100% deterministically testable and replayable.

## 3. UI Primitives (~10 Typed Nodes)

- **Layout (Flexbox subset, zero CSS cascade bugs):** `Row`, `Col`, `Stack`, `Scroll` (`gap`, `pad`, `align`, `grow`)
- **Controls:** `Box`, `Text`, `Button(label, action)`, `Input(value, on_change)`, `Canvas(draw_cmds)`
- **Typed `Style` & Design Tokens:** Strongly typed `Color`, `Radius`, `Space`, `Border`, `Shadow`, `Opacity`, `FontSize`, plus composable presets (`Style.card()`, `Style.button_primary()`) — autocomplete-able, zero class-name typos, zero CSS specificity conflicts.

## 4. Effortless Animations (Pure Springs & Tweens)

Animations are ordinary values inside `AppState`, stepped purely by `dt: Millis`:

- **Springs** (`Spring { value, target, velocity, stiffness, damping }`): physically smooth, naturally interruptible mid-flight (SwiftUI feel).
- **Tweens** (`Tween { from, to, elapsed, duration, ease }`): deterministic easing curves (`OutCubic`, `InOutQuad`, `Linear`).
- Zero `useEffect` / `requestAnimationFrame` state desync; animations can be unit-tested at exact timestamps (`t = 0ms, 150ms, 300ms`) and scrubbed backward/forward.

## 5. GPU-Capable With Automatic Non-GPU Fallback

Core SAL code never requires a GPU or WebGPU:

- **Browser DOM:** A tiny ~250-line JS host projects `Row`/`Col`/`Text`/`Button`/`Input` directly to **real native HTML DOM elements** (`<div style="display:flex">`, `<button>`, `<input>`) for native accessibility, scrolling, copy/paste, mobile keyboards, and DevTools — while `Canvas(draw_cmds)` reads SAL's flat WASM `Float32Array` **zero-copy** and renders via **WebGPU → WebGL2 → Canvas 2D** fallback.
- **Desktop & Mobile:** The exact same `UiNode` / `DrawCmd` tree projects to **SwiftUI / Metal** (iOS/macOS), **Jetpack Compose / Vulkan** (Android), **wgpu** (desktop GPU), or a **CPU software rasterizer** (cheap panel PCs, headless CI, embedded screens).
- **Embedding inside React/TS apps:** A thin `<SalHmiCanvas>` / `<SalMount>` React component mounts hot-loaded SAL `.wasm` modules directly inside existing React apps, bypassing React re-renders for 60Hz tag streams while emitting typed `onAction` callbacks back to React.

## 6. Secure Industrial HMI Architecture (Replacing DB JS + `eval()`)

For live PLC / SCADA HMI screens that must update dynamically from a database without redeploying the host app:

1. **Hot-loaded `.wasm` instead of `eval(js)`:** Each screen is compiled from pure SAL to a ~1–5 KB `.wasm` module in <1 ms and hot-swapped via `WebAssembly.instantiate(bytes)`.
2. **Zero ambient capabilities:** The `.wasm` module has no `fetch`, `WebSocket`, `setInterval`, `document`, `localStorage`, or auth cookies. Display-only screens (`effects none`) cannot even construct machine commands.
3. **Physical operator gesture gating (`must record UserGesture`):** `render_hmi` returns `Unit` and cannot emit commands. Only `on_click(read tags, take gesture: UserGesture) -> Option<PlcIntent>` can request a machine command, and `UserGesture` is minted strictly by the trusted host from a real `event.isTrusted === true` physical input event.
4. **Static un-obfuscatable manifest + Ed25519 signing:** On publish, SACE/SAL statically extracts every tag read and every `PlcCommand` variant the screen can emit, signs `(wasm_bytes + manifest_hash)`, and the backend API verifies **both** operator RBAC auth **and** that the requested command is in the signed screen's static manifest.
5. **Defense in depth:** Final physical safety interlocks always live on the backend API and the PLC itself (verifiable in SAL → IEC 61131-3 Structured Text).
6. **Pixel-exact incident replay:** Because `render_hmi` is pure, recorded `TagFrame` streams (`Good | Stale | Faulted` quality tags) can be scrubbed at 60fps to replay exactly what an operator saw during any plant event.
