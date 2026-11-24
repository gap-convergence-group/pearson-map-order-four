-- generated from card 01a12a3b-23fd-75e0-bb85-2bfb15b809e5
-- statement-hash: sha256v2:74c2e68d8fb2158735cf4e4aac8e5ea4f8ca4e946bbd08d5769c7f427cf646a3
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.rank_cardinality_continuous_family

open Matrix

namespace FixedPoints.FPC

theorem rank_cardinality_continuous_family :
    ∀ (h4 : 2 ≤ (4 : ℕ)),
      ¬ FPC.A.Countable ∧
        ∀ R : Matrix (Fin 4) (Fin 4) ℝ, R ∈ FPC.A →
          R.rank = 2 ∧ R ∈ FixedPointSet 4 ∧
            (∀ i : Fin 4, 0 < rowLen R i) ∧ EqualRowLengths R := by exact_reverting @Proofs.FPC.rank_cardinality_continuous_family.solution

end FixedPoints.FPC
