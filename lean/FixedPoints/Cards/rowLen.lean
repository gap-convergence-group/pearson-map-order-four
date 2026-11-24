-- generated from card 01a0dd3e-1fcb-7289-b3dd-e83a03ea02a1
-- statement-hash: sha256v2:0af25fd53428237d63112485317cf90a082bb2a65e51bf3c5f97e14a044479f4
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.rowLenSq
import LeanistCards

open Matrix

namespace FixedPoints

noncomputable def rowLen :
    ∀ {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (i : Fin p), ℝ :=
    fun {p} R i =>
      Real.sqrt (rowLenSq R i)

end FixedPoints
