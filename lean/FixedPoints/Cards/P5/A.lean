-- generated from card 01a0dd3e-1fd3-76e4-a90d-cde1cbde4c43
-- statement-hash: sha256v2:47397fd4981f640f3caf11c9924419a72b468f866683ca661a777a8275b62fc3
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.P5.ell
import LeanistCards

open Matrix

namespace FixedPoints.P5

noncomputable def A :
    ∀ (t c : ℝ), ℝ :=
    fun t c =>
      ell t c - 4 / 5 * t ^ 2

end FixedPoints.P5
