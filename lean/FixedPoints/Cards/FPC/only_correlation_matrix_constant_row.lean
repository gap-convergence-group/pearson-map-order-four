-- generated from card 01a12a3b-2576-797e-a47a-19c3532ec4be
-- statement-hash: sha256v2:0dcaac5fddc5510ce4f865ea19072404d6ca52155eff955340cb0290d313b904
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.FPC.only_correlation_matrix_constant_row

open Matrix

namespace FixedPoints.FPC

theorem only_correlation_matrix_constant_row :
    ∀ (p : ℕ) (hp : 2 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
        (hR : R.PosSemidef) (hdiag : ∀ i : Fin p, R i i = 1),
      ((∃ (i : Fin p) (c : ℝ), ∀ j : Fin p, R i j = c) ↔ R = onesMat p) ∧
      (∀ (d : ℕ) (x : Fin p → Fin d → ℝ),
        (∀ i : Fin p, x i ⬝ᵥ x i = 1) →
        (∀ i j : Fin p, R i j = x i ⬝ᵥ x j) →
        (∃ (i : Fin p) (c : ℝ), ∀ j : Fin p, R i j = c) →
        ∀ i j : Fin p, x i = x j) := by exact_reverting @Proofs.FPC.only_correlation_matrix_constant_row.solution

end FixedPoints.FPC
