-- generated from card 01a0dd3e-1fe2-7e2c-a78e-c6ba1da720bc
-- statement-hash: sha256v2:372f3c69febadc8b0643fb9e7e17f06c253df6014854b98bd0d6b0f42489f368
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.EqualLength.α
import FixedPoints.Cards.EqualLength.μ
import LeanistCards

open Matrix

namespace FixedPoints.EqualLength

noncomputable def R :
    ∀ {p : ℕ} (k : ℕ) (Q : Matrix (Fin p) (Fin p) ℝ), Matrix (Fin p) (Fin p) ℝ :=
    fun {p} k Q =>
      α k Q • (1 - Q + (1 / 2 : ℝ) • (vecMulVec (qd Q) (ones p) + vecMulVec (ones p) (qd Q))
      + (μ Q / 4 - ((k : ℝ) + 1) ^ 2 / (4 * p)) • onesMat p)

end FixedPoints.EqualLength
