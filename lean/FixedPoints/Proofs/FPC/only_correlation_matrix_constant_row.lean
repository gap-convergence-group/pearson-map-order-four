import FixedPoints.Defs
import FixedPoints.Group
open Matrix
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.only_correlation_matrix_constant_row

theorem solution :
    ∀ (p : ℕ) (hp : 2 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R.PosSemidef) (hdiag : ∀ i : Fin p, R i i = 1),
  ((∃ (i : Fin p) (c : ℝ), ∀ j : Fin p, R i j = c) ↔ R = onesMat p) ∧
  (∀ (d : ℕ) (x : Fin p → Fin d → ℝ),
    (∀ i : Fin p, x i ⬝ᵥ x i = 1) →
    (∀ i j : Fin p, R i j = x i ⬝ᵥ x j) →
    (∃ (i : Fin p) (c : ℝ), ∀ j : Fin p, R i j = c) →
    ∀ i j : Fin p, x i = x j) := by
  intro p hp R hR hdiag
  have hsymm (i j : Fin p) : R i j = R j i := by
    simpa using hR.isHermitian.apply j i
  have hconst : (∃ (i : Fin p) (c : ℝ), ∀ j : Fin p, R i j = c) →
      R = onesMat p := by
    rintro ⟨a, c, hrow⟩
    have hc : c = 1 := (hrow a).symm.trans (hdiag a)
    have hrow1 (j : Fin p) : R a j = 1 := (hrow j).trans hc
    have hcol1 (j : Fin p) : R j a = 1 := (hsymm j a).trans (hrow1 j)
    ext i j
    have hz : R *ᵥ (Pi.single j 1 - Pi.single a 1) = 0 := by
      apply hR.dotProduct_mulVec_zero_iff.mp
      simp [mulVec_sub, sub_dotProduct, dotProduct_sub, hdiag, hrow1, hcol1]
    have he := congrFun hz i
    simpa [mulVec_sub, hcol1, onesMat, sub_eq_zero] using he
  constructor
  · constructor
    · exact hconst
    · intro h
      refine ⟨⟨0, by omega⟩, 1, ?_⟩
      intro j
      rw [h]
      rfl
  · intro d x _hunit hGram hrow i j
    have hall (k l : Fin p) : x k ⬝ᵥ x l = 1 := by
      rw [← hGram k l, hconst hrow]
      rfl
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp [sub_dotProduct, dotProduct_sub, hall]

end FixedPoints.Proofs.FPC.only_correlation_matrix_constant_row
