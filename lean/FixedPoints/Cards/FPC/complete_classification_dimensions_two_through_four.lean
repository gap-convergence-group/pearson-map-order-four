-- generated from card 01a12a3b-2473-71e9-b12d-c9b9094e7b86
-- statement-hash: sha256v2:b33c78d345edc5b1dff46304d504d1b69673de26e12e87e519f14cfcd4aa5fea
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four

open Matrix

namespace FixedPoints.FPC

theorem complete_classification_dimensions_two_through_four :
    ∀ (_hcStar : ∃! c : ℝ,
        (121 / 1000 < c ∧ c < 122 / 1000) ∧
          33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0),
      (fun S : (p : ℕ) → Set (Matrix (Fin p) (Fin p) ℝ) =>
        FixedPointSet 2 = S 2 ∧
        S 2 = { (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) } ∧
        FixedPointSet 3 =
          S 3 ∪
            {R | ∃ π : Equiv.Perm (Fin 3),
              R = (!![1, -1, 0; -1, 1, 0; 0, 0, 1] :
                Matrix (Fin 3) (Fin 3) ℝ).submatrix π π} ∪
            { (3 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
              (1 / 2 : ℝ) • onesMat 3 } ∧
        FixedPointSet 4 =
          FPC.A ∪ S 4 ∪ FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) ∪
            {FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V ∧
        (FixedPointSet 2).ncard = 1 ∧
        (FixedPointSet 3).ncard = 7 ∧
        List.Pairwise Disjoint
          [FPC.A, S 4, FPC.Orb FPC.Q, FPC.Orb (FPC.W FPC.cStar),
            {FPC.T}, FPC.Orb FPC.U, FPC.Orb FPC.V] ∧
        (FixedPointSet 4 \ FPC.A).ncard = 36 ∧
        (∀ R ∈ FixedPointSet 4 \ FPC.A,
          ∃ ε > (0 : ℝ), ∀ R' ∈ FixedPointSet 4,
            (∀ i j, |R' i j - R i j| < ε) → R' = R) ∧
        (S 4).ncard = 7 ∧
        (FPC.Orb FPC.Q).ncard = 6 ∧
        (FPC.Orb (FPC.W FPC.cStar)).ncard = 12 ∧
        ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)).ncard = 1 ∧
        (FPC.Orb FPC.U).ncard = 4 ∧
        (FPC.Orb FPC.V).ncard = 6)
      (fun p => {R | ∃ s : Fin p → ℝ,
        (∀ i, s i = -1 ∨ s i = 1) ∧ s ≠ ones p ∧ s ≠ -ones p ∧
          R = vecMulVec s s}) := by exact_reverting @Proofs.FPC.complete_classification_dimensions_two_through_four.solution

end FixedPoints.FPC
