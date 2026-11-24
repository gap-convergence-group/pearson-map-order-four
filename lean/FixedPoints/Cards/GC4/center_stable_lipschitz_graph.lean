-- generated from card 01a2067e-72d9-7dcb-9020-7212e8e8b466
-- statement-hash: sha256v2:bd269c1af946e0d35ceb18debc051eaf5be53a083e5bcf5a42d875481a803ffb
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards
import FixedPoints.Proofs.GC4.center_stable_lipschitz_graph

open scoped NNReal

namespace FixedPoints.GC4

theorem center_stable_lipschitz_graph :
    ∀ {V Y : Type _}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      (C : V →L[ℝ] V) (A : Y ≃L[ℝ] Y) (γ : ℝ) (δ : ℝ≥0)
      (f : V × Y → V) (g : V × Y → Y),
      1 < γ →
      ‖C‖ < γ →
      ‖(A.symm : Y →L[ℝ] Y)‖ < γ⁻¹ →
      LipschitzWith δ f → LipschitzWith δ g →
      f 0 = 0 → g 0 = 0 →
      (δ : ℝ) * max (1 / (γ - ‖C‖))
          (‖(A.symm : Y →L[ℝ] Y)‖ / (1 - γ * ‖(A.symm : Y →L[ℝ] Y)‖)) < 1 →
        ∃ ψ : V → Y, (∃ K : ℝ≥0, LipschitzWith K ψ) ∧ ψ 0 = 0 ∧
          ∀ z : ℕ → V × Y,
            Bornology.IsBounded (Set.range z) →
            (∀ k, (z (k + 1)).1 = C (z k).1 + f (z k) ∧
                  (z (k + 1)).2 = A (z k).2 + g (z k)) →
            ∀ k, (z k).2 = ψ (z k).1 := by exact_reverting @Proofs.GC4.center_stable_lipschitz_graph.solution

end FixedPoints.GC4
