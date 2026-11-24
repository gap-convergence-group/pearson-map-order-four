-- generated from card 01a0e698-bfbf-745c-b209-35d2aebbd27a
-- statement-hash: sha256v2:3884dbceb58f86ebc3e8f618a0789879f4ac955f25c708d5ba7925ad89fb331d
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.TwoCore
import LeanistCards
import FixedPoints.Proofs.TwoCoreAlgebraic.explicit_reconstruction_of_the_order_two

namespace FixedPoints.TwoCoreAlgebraic

theorem explicit_reconstruction_of_the_order_two :
    ∀ (p : ℕ) (t n : Fin 2 → ℝ) (r : Fin 2 → ℕ) (z w : ℝ),
      0 < p →
      0 < t 0 → 0 < t 1 → t 0 + t 1 < (p : ℝ) →
      0 < n 0 → 0 < n 1 → (∀ i, 1 ≤ r i) →
      0 < z → 0 ≤ w →
      TwoCore.cubic p t z w = 0 →
      TwoCore.normResidual p t n r z w = 0 →
      Core.G (Core.K0 p t) (TwoCore.alpha p t n r z w) =
          TwoCore.explicitCore p t n r z w ∧
        (TwoCore.explicitCore p t n r z w).PosDef := by exact_reverting @Proofs.TwoCoreAlgebraic.explicit_reconstruction_of_the_order_two.solution

end FixedPoints.TwoCoreAlgebraic
