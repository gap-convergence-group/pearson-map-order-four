-- generated from card 01a0dd3e-1fd0-782d-a2d4-0f84515d9bbf
-- statement-hash: sha256v2:a6140bb9d62fa8d750f97da6134b009a36d794176a2b0b86c5df2c98e19253df
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.P5.s
import LeanistCards

open Matrix

namespace FixedPoints.P5

noncomputable def u :
    ∀ (t c : ℝ), ℝ :=
    fun t c =>
      (s t c + t) / 2

end FixedPoints.P5
