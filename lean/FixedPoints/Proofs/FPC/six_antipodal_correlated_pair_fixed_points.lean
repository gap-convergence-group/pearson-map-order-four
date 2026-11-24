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
namespace FixedPoints.Proofs.FPC.six_antipodal_correlated_pair_fixed_points

theorem solution :
    ∀ (_hp : 2 ≤ (4 : ℕ)),
  (FPC.Orb FPC.V).ncard = 6 ∧
  ∀ R : Matrix (Fin 4) (Fin 4) ℝ, R ∈ FPC.Orb FPC.V →
    R ∈ FixedPointSet 4 ∧
    (∀ i : Fin 4, 0 < rowLen R i) ∧
    R.rank = 3 ∧
    ∃ (a b c : Fin 3 → ℝ) (π : Equiv.Perm (Fin 4)),
      a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ c ⬝ᵥ c = 1 ∧
      a ⬝ᵥ b = 0 ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = (1 / 3 : ℝ) ∧
      ∀ i j : Fin 4,
        R (π i) (π j) = (![a, -a, b, c] i) ⬝ᵥ (![a, -a, b, c] j) := by
  intro _hp
  have hroot : ∃! c : ℝ,
      (121 / 1000 < c ∧ c < 122 / 1000) ∧
        33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using
      (FixedPoints.FPC.isolating_intervals_coupled_quartic _ rfl).2
  refine ⟨(FixedPoints.FPC.exact_permutation_orbit_counts hroot).2.2.2.2.2.2, ?_⟩
  intro R hR
  have h := (FixedPoints.FPC.four_dimensional_rank_three_classification R).2
    (Or.inr hR)
  rcases h with ⟨hpsd, hdiag, hrank, hpos, heq⟩
  rcases hR with ⟨σ, rfl⟩
  have hne : V.submatrix σ σ ≠ onesMat 4 := by
    intro he
    have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ =>
      M (σ.symm 0) (σ.symm 1)) he
    norm_num [Matrix.submatrix, V, onesMat] at hij
  refine ⟨⟨⟨hpsd, hdiag, hne⟩, heq⟩, hpos, hrank,
    ![1, 0, 0], ![0, 1, 0], ![0, 1 / 3, Real.sqrt 8 / 3], σ.symm, ?_⟩
  have hs : Real.sqrt 8 ^ 2 = (8 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [dotProduct, Fin.sum_univ_succ]
  · norm_num [dotProduct, Fin.sum_univ_succ]
  · norm_num [dotProduct, Fin.sum_univ_succ, div_pow, ← pow_two, hs]
  · norm_num [dotProduct, Fin.sum_univ_succ]
  · norm_num [dotProduct, Fin.sum_univ_succ]
  · norm_num [dotProduct, Fin.sum_univ_succ]
  · intro i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [V, dotProduct, Fin.sum_univ_succ, div_pow, ← pow_two, hs]

end FixedPoints.Proofs.FPC.six_antipodal_correlated_pair_fixed_points
