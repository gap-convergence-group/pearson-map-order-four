-- generated from card 01a12a3b-23d8-753b-ae77-711ff7c63b16
-- statement-hash: sha256v2:bf2d8a69e10f80ee2bc6974248be7eff5f8780fb6d74494b63ee04a3004e310d
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.CFP

def CorrelationMatrices :
    ∀ (p : ℕ), Set (Matrix (Fin p) (Fin p) ℝ) :=
    fun p => {R | R.PosSemidef ∧ ∀ i, R i i = 1}

end FixedPoints.CFP
