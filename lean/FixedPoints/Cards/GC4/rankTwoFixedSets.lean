-- generated from card 01a1a024-34a1-7ff1-817f-332e0bc00e9f
-- statement-hash: sha256v2:2b112b9069148df3aa02ee6bff0bd888a30205c0f1375be2787e4184569e1654
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def rankTwoFixedSets :
    Set (Set (Matrix (Fin 4) (Fin 4) ℝ)) :=
    {FPC.Orb FPC.Q, FPC.Orb (FPC.W FPC.cStar), FPC.A}

end FixedPoints.GC4
