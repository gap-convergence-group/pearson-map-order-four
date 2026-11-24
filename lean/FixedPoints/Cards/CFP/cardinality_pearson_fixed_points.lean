-- generated from card 01a12a3b-248f-7b60-9f41-c244324af6bc
-- statement-hash: sha256v2:586ab2fe297b0063925a44d7ddd099e666d2aab631d5de99afa46751f25c1af4
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.cardinality_pearson_fixed_points

namespace FixedPoints.CFP

theorem cardinality_pearson_fixed_points :
    ∀ (p : ℕ) (_hp : 2 ≤ p),
      (p = 2 → Cardinal.mk ↥(FixedPointSet p) = 1) ∧
      (p = 3 → Cardinal.mk ↥(FixedPointSet p) = 7) ∧
      (4 ≤ p → Cardinal.mk ↥(FixedPointSet p) = Cardinal.mk ℝ) := by exact_reverting @Proofs.CFP.cardinality_pearson_fixed_points.solution

end FixedPoints.CFP
