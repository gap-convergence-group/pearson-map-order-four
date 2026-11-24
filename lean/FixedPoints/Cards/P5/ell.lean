-- generated from card 01a0dd3e-1fce-7e1e-b9a4-97223d3f13e8
-- statement-hash: sha256v2:638bd6fe33868a688be850c2bdd432a0040a6b1cd0fc5caadedf9f712c8f9b68
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.P5

noncomputable def ell :
    ∀ (t c : ℝ), ℝ :=
    fun t c =>
      2 + 2 / 5 * (t ^ 2 + t * c - c ^ 2)

end FixedPoints.P5
