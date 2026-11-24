-- generated from card 01a0dd3e-1fd6-7cac-beab-794393a9695b
-- statement-hash: sha256v2:3384dc2c12e19908b7828b0c204edfe994ddd8ef6053dcc90a7320c41abf3815
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.P5.ell
import LeanistCards

open Matrix

namespace FixedPoints.P5

noncomputable def α :
    ∀ (t c : ℝ), ℝ :=
    fun t c =>
      4 - ell t c

end FixedPoints.P5
