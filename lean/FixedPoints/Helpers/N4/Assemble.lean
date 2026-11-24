import Mathlib
import FixedPoints.Helpers.N4.Small
import FixedPoints.Helpers.N4.Perm
import FixedPoints.Helpers.N4.CurveCover
import FixedPoints.Helpers.N4.TypeT
import FixedPoints.Helpers.N4.TypeQ
import FixedPoints.Helpers.N4.TypeV
import FixedPoints.Helpers.N4.TypeU
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Helpers.N4.Basic
import FixedPoints.Cards.FPC.complete_four_dimensional_fixed_point_classification

/-!
# `RetainedSmall` at every fixed point that is not a sign matrix

By the classification of the fixed points of order four, a fixed point that is not a sign matrix is
a relabelling of `FPC.Q`, `FPC.W FPC.cStar`, `FPC.U`, `FPC.V`, is `FPC.T`, or lies on the fixed curve
`FPC.A`. The two types handled by the second criterion are taken as hypotheses here.
-/

open Set FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Spectra FixedPoints.Helpers.N4Small

namespace FixedPoints.Helpers.N4Assemble
lemma mem_fixedPointSet_of_pearson_eq (N : Matrix (Fin 4) (Fin 4) ℝ)
    (hN : NaturalDomain N) (hfix : pearson N = N) : N ∈ FixedPointSet 4 := by
  refine ⟨hN, ?_⟩
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) N hN
  ext i j
  have hij : (N * H 4 * N) i j / (rowLen N i * rowLen N j) = N i j :=
    (pearson_entry N i j).symm.trans (congrArg (fun M => M i j) hfix)
  have hmul := (div_eq_iff (mul_ne_zero (hd i).ne' (hd j).ne')).mp hij
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc
    (N * H 4 * N) i j = N i j * (rowLen N i * rowLen N j) := hmul
    _ = rowLen N i * N i j * rowLen N j := by ring

lemma retainedSmall_of_orbit (X N : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : X.IsSymm) (hsmall : RetainedSmall (offVec X)) (horb : N ∈ FPC.Orb X) :
    RetainedSmall (offVec N) := by
  obtain ⟨π, rfl⟩ := horb
  rw [← permLinear_offVec π X hX]
  exact FixedPoints.Helpers.N4Perm.retainedSmall_perm π (offVec X) hsmall

lemma Q_symm : FPC.Q.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma U_symm : FPC.U.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma V_symm : FPC.V.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma W_symm (c : ℝ) : (FPC.W c).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma curveC_symm (t : ℝ) : (GC4.curveC t).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
/-- See the module docstring. -/
theorem retainedSmall_of_fixed
    (hW : RetainedSmall (offVec (FPC.W FPC.cStar)))
    (hC : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → RetainedSmall (offVec (GC4.curveC t)))
    (N : Matrix (Fin 4) (Fin 4) ℝ) (hN : NaturalDomain N) (hfix : pearson N = N)
    (hsign : N ∉ GC4.SignFixed) :
    RetainedSmall (offVec N) := by
  have hmem := mem_fixedPointSet_of_pearson_eq N hN hfix
  have hclass := (FPC.complete_four_dimensional_fixed_point_classification
    (by norm_num) b_root_exists GC4.SignFixed rfl).1
  rw [hclass] at hmem
  rcases hmem with (((((hA | hS) | hQ) | hWorb) | hT) | hU) | hV
  · obtain ⟨t, ht0, ht1, horb⟩ := FixedPoints.Helpers.N4CurveCover.curve_cover N hA
    exact retainedSmall_of_orbit (GC4.curveC t) N (curveC_symm t) (hC t ht0 ht1) horb
  · exact (hsign hS).elim
  · exact retainedSmall_of_orbit FPC.Q N Q_symm
      FixedPoints.Helpers.N4TypeQ.retainedSmall_Q hQ
  · exact retainedSmall_of_orbit (FPC.W FPC.cStar) N (W_symm FPC.cStar) hW hWorb
  · have hNT : N = FPC.T := hT
    rw [hNT]
    exact FixedPoints.Helpers.N4TypeT.retainedSmall_T
  · exact retainedSmall_of_orbit FPC.U N U_symm
      FixedPoints.Helpers.N4TypeU.retainedSmall_U hU
  · exact retainedSmall_of_orbit FPC.V N V_symm
      FixedPoints.Helpers.N4TypeV.retainedSmall_V hV

end FixedPoints.Helpers.N4Assemble
