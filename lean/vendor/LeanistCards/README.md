# LeanistCards (vendored)

| | |
|---|---|
| Upstream repository | `Leanist4/Leanist-tools`, subdirectory `lean/` (private) |
| Commit | `01b0a77ef62460167c3bf796b460bdaafc1a39a6` |
| Licence | none stated: the upstream repository has no `LICENSE` file, and no `NOTICE` |

| File here | Upstream path | Changes |
|---|---|---|
| `LeanistCards.lean` | `lean/LeanistCards.lean` | none |
| `lean-toolchain` | `lean/lean-toolchain` | none (it says v4.28.0; Lake builds this package with the toolchain of `proofs/lean4`) |
| `lakefile.toml` | `lean/lakefile.toml` | rewritten: drops `defaultTargets` and the `LeanistCardsTest` library, adds a comment naming the source |

`LeanistCards.lean` holds the `exact_reverting` tactic that every theorem-card module uses. The rest of `lean/` is not
copied.
