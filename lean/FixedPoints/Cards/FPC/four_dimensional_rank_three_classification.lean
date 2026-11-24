-- generated from card 01a12a3b-242d-7e6a-be10-61a861b59fe1
-- statement-hash: sha256v2:879c8626a7939e456b4dd006e8b9fdea3b79396de96f100ebc8e986ec20f87b2
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.four_dimensional_rank_three_classification

open Matrix

namespace FixedPoints.FPC

theorem four_dimensional_rank_three_classification :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ),
      (R.PosSemidef ∧ (∀ i, R i i = 1) ∧ R.rank = 3 ∧
        (∀ i, 0 < rowLen R i) ∧ R * H 4 * R = D R * R * D R) ↔
      R ∈ ({FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V) := by exact_reverting @Proofs.FPC.four_dimensional_rank_three_classification.solution

end FixedPoints.FPC
