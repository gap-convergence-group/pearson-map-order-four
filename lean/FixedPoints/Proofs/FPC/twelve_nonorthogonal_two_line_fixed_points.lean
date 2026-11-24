import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.FPC.exact_permutation_orbit_counts
import FixedPoints.Cards.FPC.unequal_row_lengths_need_not_have
open Matrix
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.twelve_nonorthogonal_two_line_fixed_points

lemma H_submatrix_perm {p : ℕ} (π : Equiv.Perm (Fin p)) :
    (H p).submatrix π π = H p := by
  ext i j
  simp [H, Matrix.submatrix_apply, Matrix.one_apply, Matrix.sub_apply,
    onesMat, π.injective.eq_iff]

lemma centered_submatrix_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) :
    R.submatrix π π * H p * R.submatrix π π = (R * H p * R).submatrix π π := by
  conv_lhs => rw [← H_submatrix_perm π]
  simp only [Matrix.submatrix_mul_equiv]

lemma rowLen_submatrix_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (i : Fin p) :
    rowLen (R.submatrix π π) i = rowLen R (π i) := by
  simp only [rowLen, rowLenSq, centered_submatrix_perm, Matrix.submatrix_apply]

lemma D_submatrix_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) : D (R.submatrix π π) = (D R).submatrix π π := by
  simp [D, Matrix.submatrix_diagonal_equiv, rowLen_submatrix_perm, Function.comp_def]

lemma fixed_submatrix_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (hR : R ∈ FixedPointSet p) :
    R.submatrix π π ∈ FixedPointSet p := by
  refine ⟨⟨hR.1.1.submatrix π, fun i => hR.1.2.1 (π i), ?_⟩, ?_⟩
  · intro he
    apply hR.1.2.2
    ext i j
    have hij := congrFun (congrFun he (π.symm i)) (π.symm j)
    simpa [Matrix.submatrix, onesMat] using hij
  · rw [centered_submatrix_perm, D_submatrix_perm]
    simp only [Matrix.submatrix_mul_equiv, hR.2]

theorem solution :
    ∀ (_hp : 2 ≤ (4 : ℕ))
  (_hc : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0),
  (FPC.Orb (FPC.W FPC.cStar)).ncard = 12 ∧
  ∀ R : Matrix (Fin 4) (Fin 4) ℝ, R ∈ FPC.Orb (FPC.W FPC.cStar) →
    R ∈ FixedPointSet 4 ∧
    R.rank = 2 ∧
    (∀ i : Fin 4, 0 < rowLen R i) ∧
    ¬ EqualRowLengths R ∧
    ∃ a b : Fin 2 → ℝ,
      a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧
      a ⬝ᵥ b = FPC.cStar ∧ a ⬝ᵥ b ≠ 0 ∧
      ∃ π : Equiv.Perm (Fin 4),
        ∀ i j : Fin 4,
          R (π i) (π j) = (![a, b, b, -b] i) ⬝ᵥ (![a, b, b, -b] j) := by
  intro _hp hc
  refine ⟨(FixedPoints.FPC.exact_permutation_orbit_counts hc).2.2.2.1, ?_⟩
  intro R hR
  rcases FixedPoints.FPC.unequal_row_lengths_need_not_have hc with
    ⟨_, _, hfixed, _, hrank, hpos, _, _, hdiff, hdiffpos,
      hgram, hunit, _, _, hab, hcpos, _, _⟩
  rcases hR with ⟨π, rfl⟩
  refine ⟨fixed_submatrix_perm _ π hfixed, ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.rank_submatrix] using hrank
  · intro i
    rw [rowLen_submatrix_perm]
    exact hpos (π i)
  · intro hequal
    have he := hequal (π.symm 1) (π.symm 0)
    simp only [rowLen_submatrix_perm, Equiv.apply_symm_apply] at he
    rw [he] at hdiff
    linarith
  · refine ⟨![1, 0], ![FPC.cStar, Real.sqrt (1 - FPC.cStar ^ 2)],
      ?_, ?_, hab, ?_, π.symm, ?_⟩
    · simp [dotProduct, Fin.sum_univ_succ]
    · simpa using hunit 1
    · rw [hab]
      exact ne_of_gt hcpos
    · intro i j
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
      rw [← hgram]
      rfl

end FixedPoints.Proofs.FPC.twelve_nonorthogonal_two_line_fixed_points
