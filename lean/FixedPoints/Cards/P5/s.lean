-- generated from card 01a0dd3e-1fcf-7618-809f-45648a639279
-- statement-hash: sha256v2:c8caf1100039c81f68f1286b5156caba3a3967384ad8a9e61e5eb13a9ac8fb56
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.P5.ell
import LeanistCards

open Matrix

namespace FixedPoints.P5

noncomputable def s :
    ∀ (t c : ℝ), ℝ :=
    fun t c =>
      Real.sqrt (ell t c - t ^ 2)

end FixedPoints.P5
