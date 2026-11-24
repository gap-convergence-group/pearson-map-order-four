-- generated from card 01a0dd3e-1fd9-77aa-8db8-9b02513052dc
-- statement-hash: sha256v2:994142ce02e6ed9ffb03df1e0f16ad459a879229f72fedc19582b98ebadde541
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.P5.N
import FixedPoints.Cards.P5.α
import FixedPoints.Cards.P5.η
import LeanistCards

open Matrix

namespace FixedPoints.P5

noncomputable def Φ :
    ∀ (c t : ℝ), ℝ :=
    fun c t =>
      N t c - c * Real.sqrt (α t c * η t c)

end FixedPoints.P5
