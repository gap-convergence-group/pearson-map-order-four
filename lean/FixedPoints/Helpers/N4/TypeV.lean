import Mathlib
import FixedPoints.Helpers.N4.Small
import FixedPoints.Helpers.N4.Diag
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Helpers.N4.Basic

/-!
# `RetainedSmall` at the fixed point `FPC.V`

The derivative of `coordMap` there is diagonalisable with at least two eigenvalues above `1`
separated from the others, so the first criterion applies.
-/

open Set FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Spectra FixedPoints.Helpers.N4Small

namespace FixedPoints.Helpers.N4TypeV
open Matrix

lemma corr_offVec_V : corrOfVec (offVec FPC.V) = FPC.V := by
  apply corr_offVec
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

lemma offVec_V_mem_coordDomain : offVec FPC.V ∈ coordDomain := by
  change ∀ i, 0 < (corrOfVec (offVec FPC.V) * H 4 * corrOfVec (offVec FPC.V)) i i
  rw [corr_offVec_V]
  intro i
  fin_cases i <;>
    norm_num [FPC.V, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.one_apply, Matrix.vecMul, dotProduct, Finset.filter_singleton]

noncomputable def basisV (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
     -1, 1, 0, 1, 0, 0;
     -1, 0, 1, 0, 1, 0;
     0, -1, 0, 1, 0, 0;
     0, 0, -1, 0, 1, 0;
     -q, 3, 3, 3, 3, -18 + 3*q]

noncomputable def basisInvV (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
     1/2, 1/2, 0, -1/2, 0, 0;
     1/2, 0, 1/2, 0, -1/2, 0;
     1/2, 1/2, 0, 1/2, 0, 0;
     1/2, 0, 1/2, 0, 1/2, 0;
     1/3, 2/11 + (1/33)*q, 2/11 + (1/33)*q, 0, 0, -2/33 + (-1/99)*q]

noncomputable def eigenV (q : ℝ) : Fin 6 → ℝ :=
  ![0, (1/3)*q, (1/3)*q, (4/3)*q, (4/3)*q, 2]

set_option maxHeartbeats 1000000 in
lemma basisV_right_inv (q : ℝ) (hq : q^2 = 3) : basisV q * basisInvV q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basisV, basisInvV, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.one_apply] <;>
    ring_nf <;> norm_num [hq]

lemma basisV_det_ne_zero : (basisV (Real.sqrt 3)).det ≠ 0 := by
  exact Matrix.det_ne_zero_of_right_inverse
    (basisV_right_inv (Real.sqrt 3) (Real.sq_sqrt (by norm_num)))

set_option maxHeartbeats 1000000 in
lemma basisV_diagonalizes (q : ℝ) :
    basisV q * JP q = Matrix.diagonal (eigenV q) * basisV q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basisV, eigenV, JP, Matrix.diagonal_mul, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.cons_val] <;> ring

lemma eigenV_bounds :
    (∀ i ∈ ({3, 4, 5} : Finset (Fin 6)), 2 ≤ |eigenV (Real.sqrt 3) i|) ∧
    (∀ i, i ∉ ({3, 4, 5} : Finset (Fin 6)) → |eigenV (Real.sqrt 3) i| ≤ 1) := by
  set q := Real.sqrt 3
  have hq : 0 ≤ q := Real.sqrt_nonneg 3
  have hsq : q^2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo : 2 ≤ (4/3 : ℝ)*q := by nlinarith
  have hhi : (1/3 : ℝ)*q ≤ 1 := by nlinarith
  have habs₁ : |(1/3 : ℝ)*q| = (1/3 : ℝ)*q := abs_of_nonneg (by positivity)
  have habs₄ : |(4/3 : ℝ)*q| = (4/3 : ℝ)*q := abs_of_nonneg (by positivity)
  constructor
  · intro i hi
    fin_cases i <;> norm_num [eigenV, habs₄] at * <;> exact hlo
  · intro i hi
    fin_cases i <;> norm_num [eigenV, habs₁] at * <;> exact hhi
/-- The retained set near `FPC.V` has dimension below five. -/
theorem retainedSmall_V : RetainedSmall (offVec FPC.V) := by
  apply FixedPoints.Helpers.N4Diag.retainedSmall_of_diag
    (offVec FPC.V) offVec_V_mem_coordDomain
    (basisV (Real.sqrt 3)) basisV_det_ne_zero (eigenV (Real.sqrt 3))
    (by rw [corr_offVec_V, jacobian_P]; exact basisV_diagonalizes (Real.sqrt 3))
    ({3, 4, 5} : Finset (Fin 6)) 1 2
    (by norm_num) (by norm_num) (by norm_num)
    eigenV_bounds.1 eigenV_bounds.2
  norm_num

end FixedPoints.Helpers.N4TypeV
