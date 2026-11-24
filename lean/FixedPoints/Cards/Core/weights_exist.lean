-- generated from card 01a0e698-bf43-7629-9416-62ff91b9dfbf
-- statement-hash: sha256v2:4d445cbf74bc5f180437b8b32f3c8b12bd7226e67a708ce76e5fc2516e2afd9a
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.Core.weights_exist

open scoped BigOperators

namespace FixedPoints.Core

theorem weights_exist :
    ∀ (m p : ℕ) (t n r : Fin m → ℝ),
      (∀ a, 0 < t a) →
      (∑ a, t a) < (p : ℝ) →
      (∀ a, 0 < n a) →
      (∀ a, 1 ≤ r a) →
      ∃ α : Fin m → ℝ, Core.Normalized (Core.K0 p t) n r α := by exact_reverting @Proofs.Core.weights_exist.solution

end FixedPoints.Core
