-- generated from card 01a0e698-bf3e-749b-a836-da1d88ae1c76
-- statement-hash: sha256v2:3e0c23a6dbd4b9b39f861a0a34603a8022f4ace6b9ccb70b1bf1b6343ed3bae6
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.Core.G_diag_gt

open Matrix
open scoped BigOperators

namespace FixedPoints.Core

theorem G_diag_gt :
    ∀ {m p : ℕ} (t α : Fin m → ℝ)
      (ht : ∀ a, 0 < t a)
      (htsum : (∑ a, t a) < (p : ℝ))
      (hα : ∀ a, 0 < α a),
      ∀ i : Fin m, α i < Core.G (Core.K0 p t) α i i := by exact_reverting @Proofs.Core.G_diag_gt.solution

end FixedPoints.Core
