-- generated from card 01a0dd3e-1fc8-74f8-8083-409b15d9020f
-- statement-hash: sha256v2:375de5b6399f29342c719873eca543e55867c19e40b9149b31ab1dc7e41d26f5
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints

noncomputable def H :
    ∀ (p : ℕ), Matrix (Fin p) (Fin p) ℝ :=
    fun p =>
      1 - (p : ℝ)⁻¹ • onesMat p

end FixedPoints
