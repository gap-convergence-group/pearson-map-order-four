import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.exact_natural_domain_pearson_map

lemma rowLen_ones_zero (p : ℕ) (hp : 0 < p) (i : Fin p) :
    rowLen (onesMat p) i = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  have hz : onesMat p * H p = 0 := by
    rw [H, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    ext j k
    simp [onesMat, Matrix.mul_apply, hp0]
  simp [rowLen, rowLenSq, hz]

theorem solution :
    ∀ (p : ℕ), 2 ≤ p →
  (∀ (R : Matrix (Fin p) (Fin p) ℝ), R.PosSemidef → (∀ i, R i i = 1) →
    ((∀ i j : Fin p, 0 < rowLen R i * rowLen R j) ↔ R ≠ onesMat p)) ∧
  {R : Matrix (Fin p) (Fin p) ℝ |
      R.PosSemidef ∧ (∀ i, R i i = 1) ∧
        ∀ i j : Fin p, 0 < rowLen R i * rowLen R j} =
    {R : Matrix (Fin p) (Fin p) ℝ | NaturalDomain R} ∧
  {R : Matrix (Fin p) (Fin p) ℝ | NaturalDomain R} =
    {R : Matrix (Fin p) (Fin p) ℝ | R.PosSemidef ∧ ∀ i, R i i = 1} \ {onesMat p} := by
  intro p hp
  have hiff : ∀ (R : Matrix (Fin p) (Fin p) ℝ), R.PosSemidef →
      (∀ i, R i i = 1) →
      ((∀ i j : Fin p, 0 < rowLen R i * rowLen R j) ↔ R ≠ onesMat p) := by
    intro R hR hd
    constructor
    · intro h heq
      subst R
      let i : Fin p := ⟨0, by omega⟩
      have hi := h i i
      simpa [rowLen_ones_zero p (by omega)] using hi
    · intro hne
      have hpos := FixedPoints.Goal.every_d_i_is_positive_on p (by omega) R
        ⟨hR, hd, hne⟩
      exact fun i j => mul_pos (hpos i) (hpos j)
  refine ⟨hiff, ?_, ?_⟩
  · ext R
    change (R.PosSemidef ∧ (∀ i, R i i = 1) ∧
      ∀ i j, 0 < rowLen R i * rowLen R j) ↔ NaturalDomain R
    constructor
    · rintro ⟨hR, hd, hpos⟩
      exact ⟨hR, hd, (hiff R hR hd).mp hpos⟩
    · rintro ⟨hR, hd, hne⟩
      exact ⟨hR, hd, (hiff R hR hd).mpr hne⟩
  · ext R
    simp [NaturalDomain, and_assoc]

end FixedPoints.Proofs.CFP.exact_natural_domain_pearson_map
