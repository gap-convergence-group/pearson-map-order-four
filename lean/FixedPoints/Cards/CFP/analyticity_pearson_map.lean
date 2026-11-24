-- generated from card 01a12a3b-24e2-726a-a75d-6f50cc3fad01
-- statement-hash: sha256v2:b144534a8a567e9259a2668d76f3fde0d2e4d96b5efa78482449dda0c8b162b1
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.analyticity_pearson_map

open scoped Matrix.Norms.Frobenius

namespace FixedPoints.CFP

theorem analyticity_pearson_map :
    ∀ (p : ℕ), 2 ≤ p →
      IsOpen {R : selfAdjoint (Matrix (Fin p) (Fin p) ℝ) |
        ∀ i : Fin p, 0 < rowLen (R : Matrix (Fin p) (Fin p) ℝ) i} ∧
      AnalyticOnNhd ℝ
        (fun R : selfAdjoint (Matrix (Fin p) (Fin p) ℝ) =>
          pearson (R : Matrix (Fin p) (Fin p) ℝ))
        {R | ∀ i : Fin p, 0 < rowLen (R : Matrix (Fin p) (Fin p) ℝ) i} := by exact_reverting @Proofs.CFP.analyticity_pearson_map.solution

end FixedPoints.CFP
