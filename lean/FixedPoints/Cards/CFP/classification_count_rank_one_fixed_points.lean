-- generated from card 01a12a3b-24a0-7179-bbae-bd342d15ec15
-- statement-hash: sha256v2:62720b078d9e465945eeb1ac2b61b39c7ffaeae89a85e83067317f13710c2951
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.classification_count_rank_one_fixed_points

open Matrix

namespace FixedPoints.CFP

theorem classification_count_rank_one_fixed_points :
    ∀ (p : ℕ), 2 ≤ p →
      (∀ R : Matrix (Fin p) (Fin p) ℝ,
        (R.PosSemidef ∧ (∀ i, R i i = 1) ∧ R.rank = 1) ↔
          ∃ s : Fin p → ℝ,
            (∀ i, s i = -1 ∨ s i = 1) ∧ R = vecMulVec s s) ∧
      (∀ s : Fin p → ℝ, (∀ i, s i = -1 ∨ s i = 1) →
        (NaturalDomain (vecMulVec s s) ↔
          (∃ i, s i = -1) ∧ (∃ j, s j = 1)) ∧
        (NaturalDomain (vecMulVec s s) →
          pearson (vecMulVec s s) = vecMulVec s s)) ∧
      {R : Matrix (Fin p) (Fin p) ℝ | R ∈ FixedPointSet p ∧ R.rank = 1}.Finite ∧
      {R : Matrix (Fin p) (Fin p) ℝ | R ∈ FixedPointSet p ∧ R.rank = 1}.ncard =
        2 ^ (p - 1) - 1 := by exact_reverting @Proofs.CFP.classification_count_rank_one_fixed_points.solution

end FixedPoints.CFP
