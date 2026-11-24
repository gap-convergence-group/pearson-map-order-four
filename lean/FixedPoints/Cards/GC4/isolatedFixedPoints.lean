-- generated from card 01a1a024-34ce-78d2-9dc8-f044067f0bb1
-- statement-hash: sha256v2:9b06b447dc5a92ad5df015210970b40d8a74c84b5339f1a1a84208a08f78d6cb
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.FPC.T
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.V
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def isolatedFixedPoints :
    Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) ∪ FPC.Orb FPC.V ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.T

end FixedPoints.GC4
