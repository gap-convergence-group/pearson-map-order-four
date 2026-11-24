-- generated from card 01a0dd3e-1fdc-7052-a02d-75b56abddb0c
-- statement-hash: sha256v2:29faa5276b007ecd976fca0857aa6a3feb8d938ace236921e8f3b44b05bf7728
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.CorankTwo.μ4
import LeanistCards

open Matrix

namespace FixedPoints.CorankTwo

noncomputable def α :
    ∀ {p : ℕ} (v : Fin p → ℝ), ℝ :=
    fun {p} v =>
      4 * p / (4 * p + p * μ4 v - 9)

end FixedPoints.CorankTwo
