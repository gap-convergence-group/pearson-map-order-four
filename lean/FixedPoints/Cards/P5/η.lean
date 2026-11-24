-- generated from card 01a0dd3e-1fd7-71af-b882-24448a8908ef
-- statement-hash: sha256v2:7295bf3028afdb2bb1570abda53acf7be9a93625734ee31ba224ab0e481569d4
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.P5.A
import FixedPoints.Cards.P5.B
import FixedPoints.Cards.P5.γ
import LeanistCards

open Matrix

namespace FixedPoints.P5

noncomputable def η :
    ∀ (t c : ℝ), ℝ :=
    fun t c =>
      A t c * c ^ 2 + B - 2 * γ t * c

end FixedPoints.P5
