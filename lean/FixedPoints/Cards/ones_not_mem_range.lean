-- generated from card 01a0dd3e-21a9-78d5-92f9-115e241fb9f8
-- statement-hash: sha256v2:34d84146cd718ef22388e414db96464be30ce7a8bfa15e8a4ee9103375956af0
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.ones_not_mem_range

open Matrix Filter Topology

namespace FixedPoints

theorem ones_not_mem_range :
    ∀ {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R ∈ FixedPointSet p), ones p ∉ range R := by exact_reverting @Proofs.ones_not_mem_range.solution

end FixedPoints
