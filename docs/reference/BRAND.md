<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL Apollo brand and logo kit

Use the compact Symbol Prism on documentation pages and the banner on project entry points. SAL shares Apollo's three mission stripes, cream and slate surfaces, and warm accent palette with SACE. The 120° interlocking prism and brace-free italic wordmark identify SAL.

## Logo assets

| Use | Light surface | Dark surface |
| --- | --- | --- |
| Compact Symbol Prism | [Light mark](../../assets/logo/sal-apollo-mark-light.svg) | [Dark mark](../../assets/logo/sal-apollo-mark-dark.svg) |
| Hero or project banner | [Light banner](../../assets/logo/sal-apollo-banner-light.svg) | [Dark banner](../../assets/logo/sal-apollo-banner-dark.svg) |

The Apollo kit also describes full lockups, compact wordmarks, monochrome variants, app icon tiles, an adaptive favicon, and raster exports. The SVG pairs above are the assets available in SAL main.

## Apollo palette

| Token | Hex | Use |
| --- | --- | --- |
| Slate | `#171B20` | Dark canvas, dark icon tile, and light-mode ink. |
| Cream | `#F4EBD9` | Dark-mode ink, light icon tile, and dark prism core. |
| Off-white | `#F8F7F4` | Light canvas. |
| Terracotta | `#D86036` | First stripe and prism arm. |
| Ochre for dark surfaces | `#DCA54A` | Second stripe and prism arm on dark surfaces. |
| Ochre for light surfaces | `#C99536` | Second stripe and prism arm on light surfaces. |
| Slate teal | `#477F91` | Third stripe, third prism arm, and secondary accent. |

## Embed a banner

Use a `picture` with the dark asset selected by the reader's color scheme and the light asset as the fallback. The paths below are relative to `docs/reference/`. Use descriptive alternative text and adjust paths when embedding from another directory.

~~~html
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-banner-dark.svg" />
  <img src="../../assets/logo/sal-apollo-banner-light.svg" alt="SAL, Symbol-Addressed Language" />
</picture>
~~~

[Documentation hub](../README.md)
