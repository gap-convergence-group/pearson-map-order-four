-- generated from card 01a12a3b-24a3-71cc-b358-9904b0eb4e0e
-- statement-hash: sha256v2:647ebbf9434fddca44ebf7f02bb32ede8d7d7ef6e3d4afd27a2ff77e36f24d31
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.unique_two_dimensional_fixed_point

open Matrix

namespace FixedPoints.CFP

theorem unique_two_dimensional_fixed_point :
    ∀ (R : Matrix (Fin 2) (Fin 2) ℝ),
      ((NaturalDomain R ∧ pearson R = R) →
        R.rank = 1) ∧
      ((NaturalDomain R ∧ pearson R = R) ↔
        R = !![1, -1; -1, 1]) := by exact_reverting @Proofs.CFP.unique_two_dimensional_fixed_point.solution

end FixedPoints.CFP
