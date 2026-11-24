-- generated from card 01a12a3b-250e-7a48-a2ac-7bcf21b95aa1
-- statement-hash: sha256v2:a72d7870a6cc4a5f36cfff83e358c8b4a9e11268719d711f2d64ebc0cfa9107b
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.CFP.uniform_positive_denominator_bound

namespace FixedPoints.CFP

theorem uniform_positive_denominator_bound :
    ∀ (u : ℝ), u ∈ Set.Icc (1 / 3 : ℝ) 1 →
      ∀ i : Fin 4, (16 / 9 : ℝ) ≤ rowLenSq (CFP.R u) i := by exact_reverting @Proofs.CFP.uniform_positive_denominator_bound.solution

end FixedPoints.CFP
