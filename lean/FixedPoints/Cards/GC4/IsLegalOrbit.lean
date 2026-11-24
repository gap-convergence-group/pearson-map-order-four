-- generated from card 01a1a024-347b-7f0e-a597-1e4f2b94b77a
-- statement-hash: sha256v2:ffad5e395b19fd23e90d6d3ee7be811c7834fd77fbd3d23587f30cda05d85862
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def IsLegalOrbit :
    (ℕ → Matrix (Fin 4) (Fin 4) ℝ) → Prop :=
    fun R => (∀ k, NaturalDomain (R k)) ∧ ∀ k, R (k + 1) = pearson (R k)

end FixedPoints.GC4
