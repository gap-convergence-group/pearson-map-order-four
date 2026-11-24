import Mathlib

/-!
# The symmetric zero-diagonal matrix of a coordinate vector

`delta z` is the symmetric 4 by 4 matrix with zero diagonal whose six entries above the diagonal are the
coordinates of `z`, and `offVec A` reads those six entries off a matrix `A`. The lemmas say that `delta` is
symmetric, has zero diagonal, is additive and homogeneous, and that `offVec` and `delta` are inverse to each
other on symmetric matrices with zero diagonal.

This module imports no card. `FixedPoints.Helpers.N4.Coord` imports it and adds the lemmas about the Pearson
map in the six coordinates; a proof that needs only the algebra of `delta` imports this module alone.
Every lemma is checked by Lean.
-/

open Matrix

namespace FixedPoints.Helpers.N4Coord

noncomputable def delta (z : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, z 0, z 1, z 2; z 0, 0, z 3, z 4;
     z 1, z 3, 0, z 5; z 2, z 4, z 5, 0]

noncomputable def offVec (R : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  ![R 0 1, R 0 2, R 0 3, R 1 2, R 1 3, R 2 3]

set_option maxRecDepth 2048

lemma delta_symm (z : Fin 6 → ℝ) (i j : Fin 4) : delta z i j = delta z j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma delta_diag (z : Fin 6 → ℝ) (i : Fin 4) : delta z i i = 0 := by
  fin_cases i <;> rfl

lemma delta_offVec (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0) : delta (offVec A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [delta, offVec]
  all_goals exact hs _ _

lemma delta_offVec_entry (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : ∀ i j, A i j = A j i) (i j : Fin 4) (hij : i ≠ j) :
    delta (offVec A) i j = A i j := by
  fin_cases i <;> fin_cases j <;> simp_all [delta, offVec]
  all_goals exact hs _ _

lemma offVec_delta (z : Fin 6 → ℝ) : offVec (delta z) = z := by
  ext k
  fin_cases k <;> rfl

lemma delta_add (x y : Fin 6 → ℝ) : delta (x + y) = delta x + delta y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [delta]

lemma delta_smul (a : ℝ) (x : Fin 6 → ℝ) : delta (a • x) = a • delta x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [delta]

end FixedPoints.Helpers.N4Coord
