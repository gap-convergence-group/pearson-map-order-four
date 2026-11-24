import Mathlib
import FixedPoints.Helpers.N4.Small
import FixedPoints.Helpers.N4.Diag
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Helpers.N4.Basic

/-!
# `RetainedSmall` at the fixed point `FPC.U`

The derivative of `coordMap` there is diagonalisable with at least two eigenvalues above `1`
separated from the others, so the first criterion applies.
-/

open Set FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Spectra FixedPoints.Helpers.N4Small

namespace FixedPoints.Helpers.N4TypeU

lemma corr_U : corrOfVec (offVec FPC.U) = FPC.U := by
  apply corr_offVec
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

lemma coord_U : offVec FPC.U ∈ coordDomain := by
  intro i
  rw [corr_U]
  fin_cases i <;>
    norm_num [FPC.U, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.vecMul, dotProduct, Finset.filter_singleton]

noncomputable def eigenBasis (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 1, 0, 1, 0, 0;
     -2, -2, 3, -2, 3, 3;
     -1, 1, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0;
     0, q, 9 + (-9)*q, -q, -9 + 9*q, 0;
     q, 0, 9 + (-9)*q, -q, 0, -9 + 9*q]

noncomputable def eigenBasisInv (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1/3, 0, -1/3, -1/3, 0, 0;
     1/3, 0, 2/3, -1/3, 0, 0;
     2/9, 1/9, 2/27 + (1/27)*q, -4/27 + (-2/27)*q,
       -1/27 + (-1/27)*q, -1/27 + (-1/27)*q;
     1/3, 0, -1/3, 2/3, 0, 0;
     2/9, 1/9, -4/27 + (-2/27)*q, 2/27 + (1/27)*q,
       2/27 + (2/27)*q, -1/27 + (-1/27)*q;
     2/9, 1/9, 2/27 + (1/27)*q, 2/27 + (1/27)*q,
       -1/27 + (-1/27)*q, 2/27 + (2/27)*q]

noncomputable def eigenvalues (q : ℝ) : Fin 6 → ℝ :=
  ![0, (1/2)*q, 3/2, 3/2, (3/2)*q, (3/2)*q]

set_option maxHeartbeats 1000000 in
lemma eigenBasis_right_inverse (q : ℝ) (hq : q ^ 2 = 2) :
    eigenBasis q * eigenBasisInv q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenBasis, eigenBasisInv, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.one_apply] <;>
    ring_nf <;> norm_num [hq]

lemma eigenBasis_det_ne_zero (q : ℝ) (hq : q ^ 2 = 2) :
    (eigenBasis q).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (eigenBasis_right_inverse q hq)

set_option maxHeartbeats 1000000 in
lemma eigenBasis_diagonalizes (q : ℝ) :
    eigenBasis q * JQ q = Matrix.diagonal (eigenvalues q) * eigenBasis q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenBasis, eigenvalues, JQ, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.diagonal_apply] <;> ring

def expandingIndices : Finset (Fin 6) := {2, 3, 4, 5}

lemma expanding_eigenvalue_bound (q : ℝ) (hq : 1 ≤ q) :
    ∀ i ∈ expandingIndices, (3/2 : ℝ) ≤ |eigenvalues q i| := by
  have hnonneg : 0 ≤ q := by linarith
  intro i hi
  fin_cases i <;>
    simp_all [expandingIndices, eigenvalues, abs_mul, abs_of_nonneg hnonneg] <;>
    norm_num <;> linarith

lemma remaining_eigenvalue_bound (q : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    ∀ i, i ∉ expandingIndices → |eigenvalues q i| ≤ (1 : ℝ) := by
  intro i hi
  fin_cases i <;>
    simp_all [expandingIndices, eigenvalues, abs_mul, abs_of_nonneg hq0] <;>
    linarith

lemma expandingIndices_card : 2 ≤ expandingIndices.card := by
  decide
/-- The retained set near `FPC.U` has dimension below five. -/
theorem retainedSmall_U : RetainedSmall (offVec FPC.U) := by
  have hq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq_lower : 1 ≤ Real.sqrt 2 := by nlinarith
  have hq_upper : Real.sqrt 2 ≤ 2 := by nlinarith
  apply FixedPoints.Helpers.N4Diag.retainedSmall_of_diag
    (offVec FPC.U) coord_U (eigenBasis (Real.sqrt 2))
    (eigenBasis_det_ne_zero _ hq2) (eigenvalues (Real.sqrt 2))
    (by rw [corr_U, jacobian_Q]; exact eigenBasis_diagonalizes _)
    expandingIndices 1 (3/2)
    (by norm_num) (by norm_num) (by norm_num)
    (expanding_eigenvalue_bound _ hq_lower)
    (remaining_eigenvalue_bound _ hq0 hq_upper) expandingIndices_card

end FixedPoints.Helpers.N4TypeU
