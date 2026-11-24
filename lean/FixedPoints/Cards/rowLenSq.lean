-- generated from card 01a0dd3e-1fca-7057-9c48-c9a3cc714dbf
-- statement-hash: sha256v2:c0f0c61869ef2c5adf4d3de821e3da74e41eb9c8a041e74d2e7eded88d3684c3
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.H
import LeanistCards

open Matrix

namespace FixedPoints

noncomputable def rowLenSq :
    ∀ {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (i : Fin p), ℝ :=
    fun {p} R i =>
      (R * H p * R) i i

end FixedPoints
