-- generated from card 01a0dd3e-22d8-73ba-a5a1-9ddb6a4c837d
-- statement-hash: sha256v2:0d834c09b0c97cce673e8200c6a99772eed9c302e1ffa610f9a7314fff403258
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.CorankTwo.R_fixed

open Matrix Filter Topology

namespace FixedPoints.CorankTwo

theorem R_fixed :
    ∀ {p : ℕ} (hp : 3 ≤ p) (v : Fin p → ℝ) (hv : Admissible v), R v ∈ FixedPointSet p ∧ (R v).rank = p - 2 ∧ R v * H p * R v = α v • R v := by exact_reverting @Proofs.CorankTwo.R_fixed.solution

end FixedPoints.CorankTwo
