# Global Convergence of the Pearson Correlation Map in Order Four: Lean 4 formalization

This repository accompanies the paper *Global Convergence of the Pearson Correlation Map in Order Four*.
It holds the Lean 4 formalization of the paper's numbered results and a document generated from it.

## Contents

| Folder | What it holds |
|---|---|
| `lean/` | A Lean 4 project with the statements and proofs of the paper's 19 numbered theorems, lemmas, propositions and corollaries, and everything they depend on. `lean/FixedPoints/Manuscript/` has one file per numbered result. `lean/ALIGNMENT.md` lists, for each result, the Lean declarations placed under it. |
| `evidence/` | The evidence version (35 pages): each numbered result of the paper, as stated in the paper, paired with the Lean statements placed under it. |

Both correspond to the draft of the paper dated 3 December 2026.

## Status

- Every Lean statement placed under a numbered result is proved, without `sorry` and with only the standard
  axioms of Lean. The evidence version records the check of 3 December 2026. On the same day `#print axioms`
  on each of the 41 Lean statements placed under the numbered results printed `propext`, `Classical.choice`
  and `Quot.sound` only.
- Theorem 1 has two Lean statements. The first is its first sentence. The second states the theorem with
  its parts (i) and (ii), including the rank of each type of fixed point. It gives the parameter of type B
  as the paper defines it: the unique solution in (3/25, 1/8) of the paper's equation for ρ. Lean's own
  definition of that number uses the quartic polynomial obtained by squaring the equation, and
  `lean/FixedPoints/Helpers/N4/RhoEquation.lean` proves that the two give the same number.
- The Lean proofs do not always use the same intermediate results as the proofs in the paper. The evidence
  version lists each difference with a reason.
- Whether each Lean statement says the same thing as the paper's statement is checked by reading. The
  column `audit` of `lean/ALIGNMENT.md` shows which statements the authors have signed off (`attested`) and
  which they have not yet (`pending`).
- The evidence version was prepared with AI assistance, as the document states.

## Building

The toolchain is pinned in `lean/lean-toolchain` (Lean 4.35.0-rc3) and the dependencies in
`lean/lake-manifest.json` (Mathlib at revision `0493595ecd5da8ef14742febab99728f98e948e8`). From `lean/`,
run `lake build`.

## Third-party code

`lean/vendor/Leanist/` includes a proof of Brouwer's fixed-point theorem from Econlib (Apache License 2.0);
see `lean/vendor/Leanist/NOTICE`.

## License

Not yet chosen.
