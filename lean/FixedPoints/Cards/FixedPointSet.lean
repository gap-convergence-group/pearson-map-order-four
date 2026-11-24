-- generated from card 01a0dd3e-1fcd-7427-8eae-f603d3696020
-- statement-hash: sha256v2:48a6e89255c1ddf3b5e122745d673501636704d25a6b0a09fb7ad8b2f58f5809
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.H
import FixedPoints.Cards.D
import LeanistCards

open Matrix

namespace FixedPoints

def FixedPointSet :
    ∀ (p : ℕ), Set (Matrix (Fin p) (Fin p) ℝ) :=
    fun p =>
      {R | NaturalDomain R ∧ R * H p * R = D R * R * D R}

end FixedPoints
