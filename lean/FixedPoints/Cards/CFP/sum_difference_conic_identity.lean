-- generated from card 01a12a3b-24b3-7b15-bcd9-0941f9062e5c
-- statement-hash: sha256v2:88ef2759b748c373b2b5ac9f6912b449eb986aa0b2b076cc229a4fecd96ea854
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.sum_difference_conic_identity

namespace FixedPoints.CFP

theorem sum_difference_conic_identity :
    ∀ (u v s t : ℝ), u ∈ Set.Icc (1 / 3 : ℝ) 1 →
      v = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 →
      s = u + v →
      t = u - v →
      2 * s ^ 2 + t ^ 2 = 4 := by exact_reverting @Proofs.CFP.sum_difference_conic_identity.solution

end FixedPoints.CFP
