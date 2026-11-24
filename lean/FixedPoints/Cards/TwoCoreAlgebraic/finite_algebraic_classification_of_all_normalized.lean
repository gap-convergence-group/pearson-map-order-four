-- generated from card 01a0e698-bfbe-7a7a-bc5c-70705c861f2c
-- statement-hash: sha256v2:2e2853a27a930f2269225af70014532d453ccf62784173264d69e083ff43d591
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.TwoCore
import LeanistCards
import FixedPoints.Proofs.TwoCoreAlgebraic.finite_algebraic_classification_of_all_normalized

namespace FixedPoints.TwoCoreAlgebraic

theorem finite_algebraic_classification_of_all_normalized :
    ∀ (p : ℕ) (t n : Fin 2 → ℝ) (r : Fin 2 → ℕ),
      0 < p →
      0 < t 0 →
      0 < t 1 →
      t 0 + t 1 < (p : ℝ) →
      0 < n 0 →
      0 < n 1 →
      (∀ i, 1 ≤ r i) →
      Set.Finite {zw : ℝ × ℝ |
        0 < zw.1 ∧ 0 ≤ zw.2 ∧
        TwoCore.cubic p t zw.1 zw.2 = 0 ∧
        TwoCore.normResidual p t n r zw.1 zw.2 = 0} ∧
      Set.BijOn
        (fun zw : ℝ × ℝ => TwoCore.alpha p t n r zw.1 zw.2)
        {zw : ℝ × ℝ |
          0 < zw.1 ∧ 0 ≤ zw.2 ∧
          TwoCore.cubic p t zw.1 zw.2 = 0 ∧
          TwoCore.normResidual p t n r zw.1 zw.2 = 0}
        {α : Fin 2 → ℝ |
          Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) α} := by exact_reverting @Proofs.TwoCoreAlgebraic.finite_algebraic_classification_of_all_normalized.solution

end FixedPoints.TwoCoreAlgebraic
