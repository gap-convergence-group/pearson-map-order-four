import Mathlib
import FixedPoints.Helpers.N4.Small
import FixedPoints.Helpers.N4.Diag
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Helpers.N4.Basic

/-!
# `RetainedSmall` at the fixed point `FPC.T`

The derivative of `coordMap` there is diagonalisable with at least two eigenvalues above `1`
separated from the others, so the first criterion applies.
-/

open Set FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Spectra FixedPoints.Helpers.N4Small

namespace FixedPoints.Helpers.N4TypeT

lemma corr_offVec_T : corrOfVec (offVec FPC.T) = FPC.T := by
  apply corr_offVec
  · apply Matrix.IsSymm.ext
    intro i j
    simp [FPC.T, onesMat, Matrix.one_apply, eq_comm]
  · intro i
    norm_num [FPC.T, onesMat, Matrix.one_apply]

lemma offVec_T_mem_coordDomain : offVec FPC.T ∈ coordDomain := by
  intro i
  rw [corr_offVec_T]
  fin_cases i <;>
    norm_num [FPC.T, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply]

/-- The rows are left eigenvectors, ordered by their eigenvalues. -/
noncomputable def basisT : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 1, 1, 1, 1, 1;
     0, 0, -1, 1, 0, 0;
     0, -1, 0, 0, 1, 0;
     -1, 0, 0, 0, 0, 1;
     0, 1, -1, -1, 1, 0;
     1, 0, -1, -1, 0, 1]

noncomputable def basisTInv : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1/6, 0, 0, -1/2, -1/6, 1/3;
     1/6, 0, -1/2, 0, 1/3, -1/6;
     1/6, -1/2, 0, 0, -1/6, -1/6;
     1/6, 1/2, 0, 0, -1/6, -1/6;
     1/6, 0, 1/2, 0, 1/3, -1/6;
     1/6, 0, 0, 1/2, -1/6, 1/3]

noncomputable def eigenvaluesT : Fin 6 → ℝ := ![0, 4/3, 4/3, 4/3, 2, 2]

def expandingT : Finset (Fin 6) := {1, 2, 3, 4, 5}

set_option maxHeartbeats 1000000 in
lemma basisT_right_inverse : basisT * basisTInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basisT, basisTInv, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.one_apply]

lemma basisT_det_ne_zero : basisT.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse basisT_right_inverse

set_option maxHeartbeats 1000000 in
lemma basisT_diagonalizes :
    basisT * jacobian (corrOfVec (offVec FPC.T)) =
      Matrix.diagonal eigenvaluesT * basisT := by
  rw [corr_offVec_T, jacobian_T]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basisT, JT, eigenvaluesT, Matrix.diagonal_mul, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.cons_val]

lemma eigenvaluesT_expanding (i : Fin 6) (hi : i ∈ expandingT) :
    (4/3 : ℝ) ≤ |eigenvaluesT i| := by
  fin_cases i <;> norm_num [expandingT, eigenvaluesT] at *

lemma eigenvaluesT_complement (i : Fin 6) (hi : i ∉ expandingT) :
    |eigenvaluesT i| ≤ (1/2 : ℝ) := by
  fin_cases i <;> norm_num [expandingT, eigenvaluesT] at *

lemma expandingT_card : 2 ≤ expandingT.card := by
  norm_num [expandingT]
/-- The retained set near `FPC.T` has dimension below five. -/
theorem retainedSmall_T : RetainedSmall (offVec FPC.T) := by
  exact FixedPoints.Helpers.N4Diag.retainedSmall_of_diag
    (offVec FPC.T) offVec_T_mem_coordDomain basisT basisT_det_ne_zero
    eigenvaluesT basisT_diagonalizes expandingT (1/2) (4/3)
    (by norm_num) (by norm_num) (by norm_num)
    eigenvaluesT_expanding eigenvaluesT_complement expandingT_card

end FixedPoints.Helpers.N4TypeT
