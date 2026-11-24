-- generated from card 01a20791-1595-72de-8f0d-227301873d71
-- statement-hash: sha256v2:41dcff62d65c6b05021aa8f6bcb19b719bafae848673b222092de3d547e40bb7
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.GC4.corrOfVec
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def stratumV3 :
    Set (Fin 6 → ℝ) :=
    {v | (corrOfVec v).PosSemidef ∧ (corrOfVec v).rank = 3}

end FixedPoints.GC4
