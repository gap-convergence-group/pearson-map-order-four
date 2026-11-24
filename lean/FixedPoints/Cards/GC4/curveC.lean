-- generated from card 01a1c6cd-9907-7271-8a64-70584c6da986
-- statement-hash: sha256v2:213b3f4d571e32702b8ee171ffdb3c1731363a62afcfc2f12be63dde5c745473
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def curveC :
    ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun t =>
      let s := Real.sqrt ((1 - t ^ 2) / 2)
      let m := -(1 - 3 * t ^ 2) / 2
      let w := (1 / 2) * Real.sqrt ((1 - t ^ 2) * (1 - 9 * t ^ 2))
      !![1, t ^ 2 + 4 * t * s, m + w, m - w;
         t ^ 2 + 4 * t * s, 1, m - w, m + w;
         m + w, m - w, 1, t ^ 2 - 4 * t * s;
         m - w, m + w, t ^ 2 - 4 * t * s, 1]

end FixedPoints.GC4
