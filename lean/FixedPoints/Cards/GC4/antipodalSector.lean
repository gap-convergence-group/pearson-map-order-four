-- generated from card 01a1a024-34aa-7fc1-8d1f-a96610211676
-- statement-hash: sha256v2:22b81c995afeb28b572b4cdc1fff77bf91ee9cac865cb76dd3d240bdfa42e206
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.FPC.Orb
import FixedPoints.GC4Defs
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def antipodalSector :
    Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    {R | R ∈ CFP.CorrelationMatrices 4 ∧ ∃ a b c : ℝ, R ∈ FPC.Orb (antipodalForm a b c)}

end FixedPoints.GC4
