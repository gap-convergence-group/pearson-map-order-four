# Global Convergence of the Pearson Correlation Map in Order Four: Lean 4 formalization

This repository accompanies the paper *Global Convergence of the Pearson Correlation Map in Order Four*.
It holds the Lean 4 formalization of the paper's numbered results and two documents generated from it.

## Contents

| Folder | What it holds |
|---|---|
| `lean/` | A Lean 4 project with the statements and proofs of the paper's 19 numbered theorems, lemmas, propositions and corollaries, and everything they depend on. `lean/FixedPoints/Manuscript/` has one file per numbered result. `lean/ALIGNMENT.md` lists, for each result, the Lean declarations placed under it. |
| `evidence/` | The evidence version (32 pages): each numbered result of the paper, as stated in the paper, paired with the Lean statements placed under it. |
| `complete/` | The complete version (360 pages): the statements together with English versions of their Lean proofs. |

All three correspond to the draft of the paper dated 23 November 2026.

## Status

- Every Lean statement placed under a numbered result is proved, without `sorry` and with only the standard
  axioms of Lean. The evidence version records the check of 23 November 2026.
- The Lean proofs do not always use the same intermediate results as the proofs in the paper. The evidence
  version lists each difference with a reason.
- Whether each Lean statement says the same thing as the paper's statement is checked by reading. The
  column `audit` of `lean/ALIGNMENT.md` shows which statements the authors have signed off (`attested`) and
  which they have not yet (`pending`).
- The evidence version and the complete version were prepared with AI assistance, as each document states.

## Building

The toolchain is pinned in `lean/lean-toolchain` (Lean 4.35.0-rc3) and the dependencies, including Mathlib,
in `lean/lake-manifest.json`. From `lean/`, run `lake build`.

## Third-party code

`lean/vendor/Leanist/` includes a proof of Brouwer's fixed-point theorem from Econlib (Apache License 2.0);
see `lean/vendor/Leanist/NOTICE`.

## License

Not yet chosen.
