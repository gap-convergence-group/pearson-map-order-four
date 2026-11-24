import FixedPoints.Helpers.N4.Spectra

/-!
# Two definitions for the retained sets near the fixed points of order four

`RetainedSmall v₀` says that `v₀` has an open neighbourhood `W` in the coordinate space `ℝ⁶` such
that the points `v` of `W` with `det (corrOfVec v) = 0`, all of whose iterates under `coordMap` stay
in `W`, form a set of Hausdorff dimension less than `5`.

`schur v` lists the three entries of the Schur complement of the principal block of `corrOfVec v`
on the indices `0, 2`: for `R = corrOfVec v`, with `A = R[{0,2},{0,2}]`, `B = R[{0,2},{1,3}]` and
`C = R[{1,3},{1,3}]`, the matrix `C - Bᵀ A⁻¹ B` is `!![schur v 0, schur v 1; schur v 1, schur v 2]`.
The formula divides by `1 - v 1 ^ 2 = det A`; it is meant to be used where `v 1 ^ 2 ≠ 1`.
-/

open FixedPoints.GC4

namespace FixedPoints.Helpers.N4Small

/-- The points near `v₀` with singular matrix that stay near `v₀` form a set of dimension below
five. -/
def RetainedSmall (v₀ : Fin 6 → ℝ) : Prop :=
  ∃ W : Set (Fin 6 → ℝ), IsOpen W ∧ v₀ ∈ W ∧
    dimH {v : Fin 6 → ℝ | v ∈ W ∧ (corrOfVec v).det = 0 ∧ ∀ k : ℕ, coordMap^[k] v ∈ W} <
      (5 : ENNReal)

/-- The Schur complement of the principal block on the indices `0, 2` of `corrOfVec v`, as the
vector of its entries `(1,1)`, `(1,2)`, `(2,2)`. -/
noncomputable def schur (v : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![1 - (v 0 ^ 2 - 2 * v 1 * v 0 * v 3 + v 3 ^ 2) / (1 - v 1 ^ 2),
    v 4 - (v 0 * v 2 - v 1 * (v 0 * v 5 + v 2 * v 3) + v 3 * v 5) / (1 - v 1 ^ 2),
    1 - (v 2 ^ 2 - 2 * v 1 * v 2 * v 5 + v 5 ^ 2) / (1 - v 1 ^ 2)]

end FixedPoints.Helpers.N4Small
