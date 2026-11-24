-- generated from card 01a1c6cd-9908-7db1-9a91-7a95f3aba376
-- statement-hash: sha256v2:b0c286bb54226ceda1fa04ce3b362fe19f3bf3b618d56fdee21dadbf15296158
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def corrOfVec :
    (Fin 6 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
    fun v =>
      !![1, v 0, v 1, v 2; v 0, 1, v 3, v 4; v 1, v 3, 1, v 5; v 2, v 4, v 5, 1]

end FixedPoints.GC4
