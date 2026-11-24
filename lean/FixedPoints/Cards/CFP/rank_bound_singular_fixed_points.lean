-- generated from card 01a12a3b-2496-784b-9d56-64f4a343aba3
-- statement-hash: sha256v2:5014ff615a5008c6fdac1201dbf63b01557c2dea42a63bb1c7de117b32648993
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.rank_bound_singular_fixed_points

open Matrix

namespace FixedPoints.CFP

theorem rank_bound_singular_fixed_points :
    ∀ (p : ℕ) (hp : 2 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ),
      NaturalDomain R →
        (pearson R).rank = (R * H p).rank ∧
        (R * H p).rank ≤ min R.rank (p - 1) ∧
        (pearson R = R → R.det = 0) := by exact_reverting @Proofs.CFP.rank_bound_singular_fixed_points.solution

end FixedPoints.CFP
