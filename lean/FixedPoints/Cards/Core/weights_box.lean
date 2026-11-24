-- generated from card 01a0e698-bf44-74ca-913f-1403a490088d
-- statement-hash: sha256v2:60e764c505bda8717b4099c9ced80842613702308e3fbfd9131a6d9e2d68b9f7
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.Core.weights_box

open scoped BigOperators

namespace FixedPoints.Core

theorem weights_box :
    ∀ {m : ℕ} (p : ℕ) (t n r : Fin m → ℝ),
      (∀ a, 0 < t a) →
      (∑ a, t a) < (p : ℝ) →
      (∀ a, 0 < n a) →
      (∀ a, 1 ≤ r a) →
      ∀ α : Fin m → ℝ,
        Core.Normalized (Core.K0 p t) n r α →
        ∀ a : Fin m,
          n a / (r a - 1 + (Core.eps p t)⁻¹) ≤ α a ∧
          α a ≤ n a / r a := by exact_reverting @Proofs.Core.weights_box.solution

end FixedPoints.Core
