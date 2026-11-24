-- generated from card 01a12a3b-24b0-7aff-b8ff-6f3c340d3ff3
-- statement-hash: sha256v2:3a4bb5b6b521bdf05ebf6c63b37d3978b6268c9e0a600e8191f33481bc91bd9e
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.CFP

noncomputable def R :
    ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun u =>
      let v := (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3
      let A := 2 * u ^ 2 - 1
      let B := 2 * v ^ 2 - 1
      let w := Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))
      let C := -u * v + w
      let D := -u * v - w
      !![1, A, C, D; A, 1, D, C; C, D, 1, B; D, C, B, 1]

end FixedPoints.CFP
