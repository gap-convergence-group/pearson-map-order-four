-- generated from card 01a0dd3e-1fde-7cea-9a54-754f869cacfc
-- statement-hash: sha256v2:481a693f492a053e73da2217933ba743831db89f003028b34580432b30192c73
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.Quintic

noncomputable def a :
    ∀ (c : ℝ), ℝ :=
    fun c =>
      Real.sqrt ((3 - Real.sqrt (9 - 80 * c)) / 20)

end FixedPoints.Quintic
