import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.FPC.four_dimensional_rank_three_classification
open Matrix
open scoped BigOperators
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.tetrahedral_fixed_point

theorem solution :
    ∀ (_hp : 2 ≤ (4 : ℕ)),
  ({(4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      (1 / 3 : ℝ) • onesMat 4} : Set (Matrix (Fin 4) (Fin 4) ℝ)).ncard = 1 ∧
  ((4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      (1 / 3 : ℝ) • onesMat 4) ∈ FixedPointSet 4 ∧
  (∀ i : Fin 4, 0 < rowLen
    ((4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      (1 / 3 : ℝ) • onesMat 4) i) ∧
  ((4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      (1 / 3 : ℝ) • onesMat 4).rank = 3 ∧
  ∃ X : Matrix (Fin 4) (Fin 3) ℝ,
    (4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      (1 / 3 : ℝ) • onesMat 4 = X * Xᵀ ∧
    (∀ i : Fin 4, ∑ k : Fin 3, (X i k) ^ 2 = 1) ∧
    AffineIndependent ℝ (fun i : Fin 4 => X i) ∧
    ∃ l : ℝ, 0 < l ∧
      ∀ i j : Fin 4, i ≠ j → ∑ k : Fin 3, (X i k - X j k) ^ 2 = l := by
  intro _hp
  have hT := (FixedPoints.FPC.four_dimensional_rank_three_classification T).mpr
    (by simp)
  have hne : T ≠ onesMat 4 := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) heq
    norm_num [T, onesMat, Matrix.one_apply] at h01
  have hfixed : T ∈ FixedPointSet 4 :=
    ⟨⟨hT.1, hT.2.1, hne⟩, hT.2.2.2.2⟩
  refine ⟨Set.ncard_singleton _, hfixed, hT.2.2.2.1, hT.2.2.1, ?_⟩
  let a : ℝ := Real.sqrt (1 / 3)
  have ha : a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have ha2 : a ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  let X : Matrix (Fin 4) (Fin 3) ℝ :=
    !![a, a, a; a, -a, -a; -a, a, -a; -a, -a, a]
  refine ⟨X, ?_, ?_, ?_, 8 / 3, by norm_num, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
        onesMat, Matrix.one_apply] <;> nlinarith [ha2]
  · intro i
    fin_cases i <;> norm_num [X, Fin.sum_univ_succ] <;> nlinarith [ha2]
  · rw [affineIndependent_iff_of_fintype]
    intro w hw hx i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hx
    have h0 := congrFun hx (0 : Fin 3)
    have h1 := congrFun hx (1 : Fin 3)
    have h2 := congrFun hx (2 : Fin 3)
    norm_num [X, Fin.sum_univ_succ] at hw h0 h1 h2
    apply (mul_eq_zero.mp (show w i * a = 0 from ?_)).resolve_right ha
    fin_cases i
    · change w 0 * a = 0
      linear_combination a / 4 * hw + (1 / 4 : ℝ) * h0 + (1 / 4 : ℝ) * h1 +
        (1 / 4 : ℝ) * h2
    · change w 1 * a = 0
      linear_combination a / 4 * hw + (1 / 4 : ℝ) * h0 - (1 / 4 : ℝ) * h1 -
        (1 / 4 : ℝ) * h2
    · change w 2 * a = 0
      linear_combination a / 4 * hw - (1 / 4 : ℝ) * h0 + (1 / 4 : ℝ) * h1 -
        (1 / 4 : ℝ) * h2
    · change w 3 * a = 0
      linear_combination a / 4 * hw - (1 / 4 : ℝ) * h0 - (1 / 4 : ℝ) * h1 +
        (1 / 4 : ℝ) * h2
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp at hij <;> norm_num [X, Fin.sum_univ_succ] <;> nlinarith [ha2]

end FixedPoints.Proofs.FPC.tetrahedral_fixed_point
