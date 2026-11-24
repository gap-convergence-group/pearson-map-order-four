-- generated from card 01a1a024-34b2-7b21-9615-f9732898519d
-- statement-hash: sha256v2:179abaed31796abb5ae2393a364593461e5f157f3a2cf475ab98be49a55218e4
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def supportThreeVolume :
    Matrix (Fin 4) (Fin 4) ℝ → ℝ :=
    fun R =>
      (∏ i : Fin 3, (R.submatrix (Fin.succAbove i.castSucc) (Fin.succAbove i.castSucc)).det) ^
        (1 / 3 : ℝ)

end FixedPoints.GC4
