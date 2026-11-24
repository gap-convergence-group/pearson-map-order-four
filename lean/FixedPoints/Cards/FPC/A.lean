-- generated from card 01a12a3b-2581-7fb0-a238-577cf99647ae
-- statement-hash: sha256v2:dd0473edd76a6fa63f32788e0714e26d57e00d7eff7a722a1465e5fa29382bfd
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.CFP.R
import FixedPoints.Cards.FPC.Orb
import LeanistCards

open Matrix

namespace FixedPoints.FPC

def A :
    Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    fun M => ∃ u ∈ Set.Icc (1 / 3 : ℝ) 1, M ∈ FixedPoints.FPC.Orb (FixedPoints.CFP.R u)

end FixedPoints.FPC
