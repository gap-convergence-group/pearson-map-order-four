-- generated from card 01a12a3b-244c-7dec-b949-1be3765dbe79
-- statement-hash: sha256v2:3ed62d28c9524d62d1c1783c50ed9bfc4945c0a79a66dfc1490245a284be71c6
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.exact_permutation_orbit_counts

open Matrix

namespace FixedPoints.FPC

theorem exact_permutation_orbit_counts :
    ∀ (hcStar : ∃! c : ℝ,
        (121 / 1000 < c ∧ c < 122 / 1000) ∧
          33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0),
      (FPC.Orb (vecMulVec (![1, 1, 1, -1] : Fin 4 → ℝ)
        (![1, 1, 1, -1] : Fin 4 → ℝ))).ncard = 4 ∧
      (FPC.Orb (vecMulVec (![1, 1, -1, -1] : Fin 4 → ℝ)
        (![1, 1, -1, -1] : Fin 4 → ℝ))).ncard = 3 ∧
      (FPC.Orb FPC.Q).ncard = 6 ∧
      (FPC.Orb (FPC.W FPC.cStar)).ncard = 12 ∧
      (FPC.Orb FPC.T).ncard = 1 ∧
      (FPC.Orb FPC.U).ncard = 4 ∧
      (FPC.Orb FPC.V).ncard = 6 := by exact_reverting @Proofs.FPC.exact_permutation_orbit_counts.solution

end FixedPoints.FPC
