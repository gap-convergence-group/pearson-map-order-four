-- generated from card 01a12a3b-243f-7cf9-8fe8-b2b86d6851b3
-- statement-hash: sha256v2:0dbafa327d8dacdec811588a59dcf83bbb5dbda24a5edbd0a8dce6b3518c7831
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.selection_coupled_fixed_point_root

namespace FixedPoints.FPC

theorem selection_coupled_fixed_point_root :
    ∀ (h_isolation : ∃! r : ℝ,
        (121 / 1000 < r ∧ r < 122 / 1000) ∧
          33 * r ^ 4 - 28 * r ^ 3 + 166 * r ^ 2 - 28 * r + 1 = 0),
      (∀ c : ℝ, 121 / 1000 < c → c < 122 / 1000 →
        0 < 7 * c / 2 - (1 + c ^ 2) / 4) ∧
      ∀ c : ℝ, 121 / 1000 < c → c < 122 / 1000 →
        33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 →
        (0 < c ∧ c < 1) ∧
        7 * c / 2 - (1 + c ^ 2) / 4 =
          Real.sqrt 2 * c * Real.sqrt (1 - c ^ 2) ∧
        c = FPC.cStar := by exact_reverting @Proofs.FPC.selection_coupled_fixed_point_root.solution

end FixedPoints.FPC
