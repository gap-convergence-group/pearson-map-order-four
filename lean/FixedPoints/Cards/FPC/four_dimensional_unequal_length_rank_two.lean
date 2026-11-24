-- generated from card 01a12a3b-242a-7c2c-93e3-93c91ab2d251
-- statement-hash: sha256v2:51bf9943a7dbcd75744f4b9ecdd8a88f11bb1a92190d1e16a7479eea183da396
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.four_dimensional_unequal_length_rank_two

namespace FixedPoints.FPC

theorem four_dimensional_unequal_length_rank_two :
    ∀ (hroot : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
        33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0)
      (R : Matrix (Fin 4) (Fin 4) ℝ),
      (R.PosSemidef ∧
        (∀ i : Fin 4, R i i = 1) ∧
        R.rank = 2 ∧
        (∀ i : Fin 4, 0 < rowLen R i) ∧
        R * H 4 * R = D R * R * D R ∧
        ¬ EqualRowLengths R) ↔
      R ∈ FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) := by exact_reverting @Proofs.FPC.four_dimensional_unequal_length_rank_two.solution

end FixedPoints.FPC
