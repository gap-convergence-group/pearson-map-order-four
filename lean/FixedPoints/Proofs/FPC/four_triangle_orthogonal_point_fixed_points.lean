import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.FPC.four_dimensional_rank_three_classification
import FixedPoints.Cards.FPC.exact_permutation_orbit_counts
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
open Matrix
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.four_triangle_orthogonal_point_fixed_points

theorem solution :
    ∀ (_hp : 2 ≤ (4 : ℕ)),
  (FPC.Orb FPC.U).ncard = 4 ∧
  ∀ R : Matrix (Fin 4) (Fin 4) ℝ, R ∈ FPC.Orb FPC.U →
    R.rank = 3 ∧
    R ∈ FixedPointSet 4 ∧
    (∀ i : Fin 4, 0 < rowLen R i) ∧
    ∀ (n : ℕ) (X : Matrix (Fin 4) (Fin n) ℝ), R = X * Xᵀ →
      ∃ π : Equiv.Perm (Fin 4),
        (∀ i : Fin 4, X i ⬝ᵥ X i = 1) ∧
        X (π 0) + X (π 1) + X (π 2) = 0 ∧
        (∀ i j : Fin 3, i ≠ j →
          X (π i.castSucc) ⬝ᵥ X (π j.castSucc) = (-1 / 2 : ℝ)) ∧
        (∀ i : Fin 3, X (π i.castSucc) ⬝ᵥ X (π 3) = 0) := by
  intro _hp
  have hc : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using
      (FixedPoints.FPC.isolating_intervals_coupled_quartic
        (Polynomial.C 33 * Polynomial.X ^ 4 - Polynomial.C 28 * Polynomial.X ^ 3 +
          Polynomial.C 166 * Polynomial.X ^ 2 - Polynomial.C 28 * Polynomial.X +
          Polynomial.C 1) rfl).2
  refine ⟨(FixedPoints.FPC.exact_permutation_orbit_counts hc).2.2.2.2.2.1, ?_⟩
  intro R hR
  have h := (FixedPoints.FPC.four_dimensional_rank_three_classification R).mpr
    (Or.inl (Or.inr hR))
  rcases h with ⟨hpos, hdiag, hrank, hlen, hfixed⟩
  rcases hR with ⟨σ, hσ⟩
  have hne : R ≠ onesMat 4 := by
    intro heq
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ =>
      M (σ.symm 0) (σ.symm 3)) heq
    norm_num [hσ, Matrix.submatrix_apply, FPC.U, onesMat] at he
  refine ⟨hrank, ⟨⟨hpos, hdiag, hne⟩, hfixed⟩, hlen, ?_⟩
  intro n X hX
  have hgram (i j : Fin 4) :
      X (σ.symm i) ⬝ᵥ X (σ.symm j) = FPC.U i j := by
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ =>
      M (σ.symm i) (σ.symm j)) hX
    simpa [hσ, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, dotProduct] using he.symm
  refine ⟨σ.symm, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa [hX, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hdiag i
  · apply dotProduct_self_eq_zero.mp
    norm_num [add_dotProduct, dotProduct_add, hgram, FPC.U]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [hgram, FPC.U]
  · intro i
    fin_cases i <;> norm_num [hgram, FPC.U]

end FixedPoints.Proofs.FPC.four_triangle_orthogonal_point_fixed_points
