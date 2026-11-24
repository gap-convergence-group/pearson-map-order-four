import Mathlib
import FixedPoints.Helpers.N4.Small
import FixedPoints.Helpers.N4.Diag
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Helpers.N4.Basic

/-!
# `RetainedSmall` at the fixed point `FPC.Q`

The derivative of `coordMap` there is diagonalisable with at least two eigenvalues above `1`
separated from the others, so the first criterion applies.
-/

open Set FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Spectra FixedPoints.Helpers.N4Small

namespace FixedPoints.Helpers.N4TypeQ

lemma corr_offVec_Q : corrOfVec (offVec FPC.Q) = FPC.Q := by
  apply corr_offVec
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

lemma offVec_Q_mem_coordDomain : offVec FPC.Q ∈ coordDomain := by
  change ∀ i, 0 < (corrOfVec (offVec FPC.Q) * H 4 * corrOfVec (offVec FPC.Q)) i i
  rw [corr_offVec_Q]
  intro i
  fin_cases i <;>
    norm_num [FPC.Q, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.cons_val, Matrix.vecMul, dotProduct, Finset.filter_singleton]

noncomputable def eigenBasis : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
     0, -1, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 1;
     -2, 1, 1, 1, 1, 0;
     0, 1, -1, -1, 1, 0;
     0, -1, -1, 1, 1, 0]

noncomputable def eigenBasisInv : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
     1/2, -1/4, 0, 1/4, 1/4, -1/4;
     1/2, 1/4, 0, 1/4, -1/4, -1/4;
     1/2, -1/4, 0, 1/4, -1/4, 1/4;
     1/2, 1/4, 0, 1/4, 1/4, 1/4;
     0, 0, 1, 0, 0, 0]

noncomputable def eigenvalues (q : ℝ) : Fin 6 → ℝ :=
  ![0, 0, 0, (1/2)*q, q, (3/2)*q]

lemma eigenBasis_right_inverse : eigenBasis * eigenBasisInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenBasis, eigenBasisInv, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.one_apply]

lemma eigenBasis_det_ne_zero : eigenBasis.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse eigenBasis_right_inverse

lemma eigenBasis_diagonalizes (q : ℝ) :
    eigenBasis * JA q = Matrix.diagonal (eigenvalues q) * eigenBasis := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenBasis, JA, eigenvalues, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.diagonal_apply] <;> ring

lemma sqrt_two_bounds : (7/5 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

lemma expanding_eigenvalues :
    ∀ i ∈ ({4, 5} : Finset (Fin 6)), (7/5 : ℝ) ≤ |eigenvalues (Real.sqrt 2) i| := by
  intro i hi
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hl := sqrt_two_bounds.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · simpa [eigenvalues, abs_of_nonneg hs] using hl
  · norm_num [eigenvalues, abs_mul, abs_of_nonneg hs]
    linarith

lemma remaining_eigenvalues :
    ∀ i, i ∉ ({4, 5} : Finset (Fin 6)) → |eigenvalues (Real.sqrt 2) i| ≤ 1 := by
  intro i hi
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hu := sqrt_two_bounds.2
  fin_cases i
  · norm_num [eigenvalues]
  · norm_num [eigenvalues]
  · norm_num [eigenvalues]
  · have hhalf : (1/2 : ℝ) * Real.sqrt 2 ≤ 1 := by linarith only [hu]
    simpa [eigenvalues, abs_mul, abs_of_nonneg hs] using hhalf
  · norm_num at hi
  · norm_num at hi
/-- The retained set near `FPC.Q` has dimension below five. -/
theorem retainedSmall_Q : RetainedSmall (offVec FPC.Q) := by
  apply FixedPoints.Helpers.N4Diag.retainedSmall_of_diag
    (offVec FPC.Q) offVec_Q_mem_coordDomain eigenBasis eigenBasis_det_ne_zero
    (eigenvalues (Real.sqrt 2))
    (by rw [corr_offVec_Q, jacobian_A]; exact eigenBasis_diagonalizes (Real.sqrt 2))
    ({4, 5} : Finset (Fin 6)) 1 (7/5)
  · norm_num
  · norm_num
  · norm_num
  · exact expanding_eigenvalues
  · exact remaining_eigenvalues
  · norm_num

end FixedPoints.Helpers.N4TypeQ
