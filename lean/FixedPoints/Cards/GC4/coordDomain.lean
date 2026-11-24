-- generated from card 01a1c6cd-9909-7175-9fff-c81f36d2d7da
-- statement-hash: sha256v2:c3072903c97afa4e78280ada2ae8bda55f7bf94be53ea5d674a6ab3a324dc8c1
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.H
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def coordDomain :
    Set (Fin 6 → ℝ) :=
    {v | ∀ i, 0 < (corrOfVec v * H 4 * corrOfVec v) i i}

end FixedPoints.GC4
