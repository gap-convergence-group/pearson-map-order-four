-- generated from card 01a12a3b-2579-78e0-9c7e-2601600940d2
-- statement-hash: sha256v2:f1836f0e21c710748dcca0d9701bbbc0680623a642734ce4a1ede0088214fece
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.exact_natural_domain_pearson_map

namespace FixedPoints.CFP

theorem exact_natural_domain_pearson_map :
    ∀ (p : ℕ), 2 ≤ p →
      (∀ (R : Matrix (Fin p) (Fin p) ℝ), R.PosSemidef → (∀ i, R i i = 1) →
        ((∀ i j : Fin p, 0 < rowLen R i * rowLen R j) ↔ R ≠ onesMat p)) ∧
      {R : Matrix (Fin p) (Fin p) ℝ |
          R.PosSemidef ∧ (∀ i, R i i = 1) ∧
            ∀ i j : Fin p, 0 < rowLen R i * rowLen R j} =
        {R : Matrix (Fin p) (Fin p) ℝ | NaturalDomain R} ∧
      {R : Matrix (Fin p) (Fin p) ℝ | NaturalDomain R} =
        {R : Matrix (Fin p) (Fin p) ℝ | R.PosSemidef ∧ ∀ i, R i i = 1} \ {onesMat p} := by exact_reverting @Proofs.CFP.exact_natural_domain_pearson_map.solution

end FixedPoints.CFP
