-- generated from card 01a12a3b-2446-7f4a-98ce-0b4d189e49b1
-- statement-hash: sha256v2:79a4015f5f278177f54e03978a61509c1c80666612f393acf9ed63026da5502a
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.FPC.zero_exact_residuals_rational_representatives

open Matrix

namespace FixedPoints.FPC

theorem zero_exact_residuals_rational_representatives :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ),
      R ∈ ({vecMulVec (![1, 1, 1, -1] : Fin 4 → ℝ) ![1, 1, 1, -1],
        vecMulVec (![1, 1, -1, -1] : Fin 4 → ℝ) ![1, 1, -1, -1],
        !![1, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1],
        (4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 / 3 : ℝ) • onesMat 4,
        !![1, -1 / 2, -1 / 2, 0; -1 / 2, 1, -1 / 2, 0;
          -1 / 2, -1 / 2, 1, 0; 0, 0, 0, 1],
        !![1, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1 / 3; 0, 0, 1 / 3, 1]}
        : Set (Matrix (Fin 4) (Fin 4) ℝ)) →
      (∀ i : Fin 4, ∃ j k : Fin 4, R i j ≠ R i k) →
      pearson R - R = 0 := by exact_reverting @Proofs.FPC.zero_exact_residuals_rational_representatives.solution

end FixedPoints.FPC
