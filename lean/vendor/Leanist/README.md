# Leanist (vendored subset)

| | |
|---|---|
| Upstream repository | `Leanist4/Leanist` (private) |
| Commit | `4689625` |
| Licence | none stated: the upstream repository has no `LICENSE` file. Its `NOTICE` is copied here. `Leanist/Vendor/Econlib/` has its own licence, Apache-2.0 (`Leanist/Vendor/Econlib/LICENSE`) |

Only the 7 modules that `FixedPoints` imports, directly or indirectly, are copied. Each file keeps its upstream path, so
each module keeps its upstream name.

| File here | Upstream path | Changes |
|---|---|---|
| `Leanist/Analysis/Degree.lean` | same | none |
| `Leanist/Geometry/Semialgebraic/Components.lean` | same | none |
| `Leanist/Topology/BrouwerBox.lean` | same | none |
| `Leanist/Vendor/Econlib/Brouwer.lean` | same | none |
| `Leanist/Vendor/Econlib/ConvexHomeomorph.lean` | same | none |
| `Leanist/Vendor/Econlib/CubicalSperner.lean` | same | none |
| `Leanist/Vendor/Econlib/FreudenthalTriangulation.lean` | same | none |
| `Leanist/Vendor/Econlib/LICENSE` | same | none |
| `Leanist/Vendor/Econlib/README.md` | same | none |
| `NOTICE` | same | none |
| `lean-toolchain` | same | none |
| `lakefile.toml` | same | rewritten: `LeanistCards` is required by path (`../LeanistCards`) instead of from its git repository; the library builds `Leanist.+` only, since only part of the library is here; `keywords` and `defaultTargets` are dropped; comments changed |

`Leanist/Vendor/Econlib/README.md` lists what Leanist itself changed from `danlyng/Econlib`.
