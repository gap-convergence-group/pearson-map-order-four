-- generated from card 01a0dd3e-1fe1-7eb4-a779-b557c1a577b5
-- statement-hash: sha256v2:1fdc92f6749175a13b5812c4fcd4b2f50c5a5fe4266cd8642d4b02fa82595035
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.EqualLength.μ
import LeanistCards

open Matrix

namespace FixedPoints.EqualLength

noncomputable def α :
    ∀ {p : ℕ} (k : ℕ) (Q : Matrix (Fin p) (Fin p) ℝ), ℝ :=
    fun {p} k Q =>
      4 * p / (4 * p + p * μ Q - ((k : ℝ) + 1) ^ 2)

end FixedPoints.EqualLength
