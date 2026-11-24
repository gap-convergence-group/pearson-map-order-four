import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.admissibility_four_point_branch

theorem solution :
    ∀ (u v a b : ℝ) (X : Matrix (Fin 4) (Fin 2) ℝ),
  u ∈ Set.Icc (1 / 3 : ℝ) 1 →
  v = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 →
  a = Real.sqrt (1 - u ^ 2) →
  b = Real.sqrt (1 - v ^ 2) →
  X = !![u, a; u, -a; -v, b; -v, -b] →
  v ∈ Set.Icc (1 / 3 : ℝ) 1 ∧
  0 ≤ 12 - 8 * u ^ 2 ∧
  (0 ≤ 1 - u ^ 2 ∧ 0 ≤ a ∧ a ^ 2 = 1 - u ^ 2) ∧
  (0 ≤ 1 - v ^ 2 ∧ 0 ≤ b ∧ b ^ 2 = 1 - v ^ 2) ∧
  (X * Xᵀ).PosSemidef ∧
  (∀ i : Fin 4, (X * Xᵀ) i i = 1) ∧
  ∀ i : Fin 4, 0 < rowLen (X * Xᵀ) i := by
  intro u v a b X hu hv ha hb hX
  have hu0 : 0 < u := by linarith [hu.1]
  have hu_sq : u ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ 1 + u by linarith)]
  have hrad : 0 ≤ 12 - 8 * u ^ 2 := by linarith
  have hslo : u + 1 ≤ Real.sqrt (12 - 8 * u ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ 9 * u + 11 by linarith)]
  have hshi : Real.sqrt (12 - 8 * u ^ 2) ≤ u + 3 := by
    apply (Real.sqrt_le_left (show 0 ≤ u + 3 by linarith)).2
    nlinarith [mul_nonneg (show 0 ≤ 3 * u - 1 by linarith [hu.1])
      (show 0 ≤ u + 1 by linarith)]
  have hvlo : (1 / 3 : ℝ) ≤ v := by rw [hv]; linarith
  have hvhi : v ≤ 1 := by rw [hv]; linarith
  have hv0 : 0 < v := by linarith
  have hv_sq : v ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hvhi) (show 0 ≤ 1 + v by linarith)]
  have hau : 0 ≤ 1 - u ^ 2 := sub_nonneg.mpr hu_sq
  have hbv : 0 ≤ 1 - v ^ 2 := sub_nonneg.mpr hv_sq
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := by rw [hb]; exact Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = 1 - u ^ 2 := by rw [ha]; exact Real.sq_sqrt hau
  have hb_sq : b ^ 2 = 1 - v ^ 2 := by rw [hb]; exact Real.sq_sqrt hbv
  have hpsd : (X * Xᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose X
  have hdiag : ∀ i : Fin 4, (X * Xᵀ) i i = 1 := by
    intro i
    fin_cases i <;> simp [hX, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [ha_sq, hb_sq]
  have hne : X * Xᵀ ≠ onesMat 4 := by
    intro heq
    have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 2) heq
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) heq
    simp [hX, Matrix.mul_apply, Fin.sum_univ_two, onesMat] at h02 h03
    nlinarith [mul_pos hu0 hv0]
  exact ⟨⟨hvlo, hvhi⟩, hrad, ⟨hau, ha0, ha_sq⟩, ⟨hbv, hb0, hb_sq⟩,
    hpsd, hdiag, FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num)
      (X * Xᵀ) ⟨hpsd, hdiag, hne⟩⟩

end FixedPoints.Proofs.CFP.admissibility_four_point_branch
