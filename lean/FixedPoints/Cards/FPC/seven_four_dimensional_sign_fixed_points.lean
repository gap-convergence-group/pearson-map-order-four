-- generated from card 01a12a3b-2400-702e-9692-2d801569b7cd
-- statement-hash: sha256v2:8e45847be7e24b527c1e26e7643c124bdddffe01e10bc3bde10767b5e4080193
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.seven_four_dimensional_sign_fixed_points

open Matrix

namespace FixedPoints.FPC

theorem seven_four_dimensional_sign_fixed_points :
    ∀ (_hp : 2 ≤ (4 : ℕ)) (S4 : Set (Matrix (Fin 4) (Fin 4) ℝ)),
      S4 = {R | ∃ s : Fin 4 → ℝ,
        (∀ i, s i = -1 ∨ s i = 1) ∧
        s ≠ ones 4 ∧ s ≠ -ones 4 ∧ R = vecMulVec s s} →
      S4.ncard = 7 ∧
      ∀ R ∈ S4,
        R.rank = 1 ∧
        R ∈ FixedPointSet 4 ∧
        (∀ i, 0 < rowLen R i) ∧
        ∃ s : Fin 4 → ℝ,
          (∀ i, s i = -1 ∨ s i = 1) ∧
          (∃ i j, s i ≠ s j) ∧ R = vecMulVec s s := by exact_reverting @Proofs.FPC.seven_four_dimensional_sign_fixed_points.solution

end FixedPoints.FPC
