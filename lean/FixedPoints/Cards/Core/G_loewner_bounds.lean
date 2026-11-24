-- generated from card 01a0e698-bf3b-721d-9358-7b3827d04670
-- statement-hash: sha256v2:ee3f1ff69a181b8bd3c919a7edba00403bfc92da2df7b215f139566a566d815e
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.Core.G_loewner_bounds

open Matrix
open scoped MatrixOrder

namespace FixedPoints.Core

theorem G_loewner_bounds :
    ∀ {m : ℕ} (p : ℕ) (t α : Fin m → ℝ),
      (∀ a, 0 < t a) →
      (∑ a, t a) < (p : ℝ) →
      (∀ a, 0 < α a) →
      Matrix.diagonal α ≤ Core.G (Core.K0 p t) α ∧
        Core.G (Core.K0 p t) α ≤ (Core.eps p t)⁻¹ • Matrix.diagonal α := by exact_reverting @Proofs.Core.G_loewner_bounds.solution

end FixedPoints.Core
