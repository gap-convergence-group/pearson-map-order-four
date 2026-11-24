-- generated from card 01a0e698-bf3c-7125-ac2a-c47097407aca
-- statement-hash: sha256v2:acf768bd78a928b87d71a97c0d574c0cf7908de666cb7a1f310f0090a9b3dd4f
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.Core.G_diag_bounds

open Matrix
open scoped BigOperators

namespace FixedPoints.Core

theorem G_diag_bounds :
    ∀ {m p : ℕ} (t α : Fin m → ℝ)
      (ht : ∀ a, 0 < t a)
      (hsum : (∑ a, t a) < (p : ℝ))
      (hα : ∀ a, 0 < α a),
      ∀ a : Fin m,
        α a ≤ Core.G (Core.K0 p t) α a a ∧
        Core.G (Core.K0 p t) α a a ≤ α a / Core.eps p t := by exact_reverting @Proofs.Core.G_diag_bounds.solution

end FixedPoints.Core
