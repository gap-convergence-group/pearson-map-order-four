-- generated from card 01a0dd3e-1fdf-74d7-93b9-292ef920e5b8
-- statement-hash: sha256v2:75c239bc1b84bcd48e74eb3bc825f3c100540d18a1cdfd91d90236dd1007b01b
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.Quintic

noncomputable def b :
    ∀ (c : ℝ), ℝ :=
    fun c =>
      Real.sqrt ((3 + Real.sqrt (9 - 80 * c)) / 20)

end FixedPoints.Quintic
