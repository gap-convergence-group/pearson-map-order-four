-- generated from card 01a0dd3e-1fd8-7786-b9a0-b9e42b076b9a
-- statement-hash: sha256v2:0c8c7f04cfcb33debf5ccccec9a77d4cafb14911b9e3ca43a44dfdaff8ee4c57
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.P5.A
import FixedPoints.Cards.P5.B
import FixedPoints.Cards.P5.γ
import LeanistCards

open Matrix

namespace FixedPoints.P5

noncomputable def N :
    ∀ (t c : ℝ), ℝ :=
    fun t c =>
      (A t c + B) * c - γ t * (1 + c ^ 2)

end FixedPoints.P5
