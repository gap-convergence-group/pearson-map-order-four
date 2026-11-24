-- generated from card 01a12a3b-24a9-710d-809a-ebb05cc52b9d
-- statement-hash: sha256v2:f7fc6101cba0686c6b6279251fa6e7e9abefaabea68b637aeb07b079f6ace508
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.complete_three_dimensional_classification

open Matrix

namespace FixedPoints.CFP

theorem complete_three_dimensional_classification :
    ∀ (R : Matrix (Fin 3) (Fin 3) ℝ),
      ((NaturalDomain R ∧ pearson R = R) ↔
        (R.rank = 1 ∧ ∃ s : Fin 3 → ℝ,
          (∀ i, s i = -1 ∨ s i = 1) ∧
          s ≠ ones 3 ∧ s ≠ -ones 3 ∧ R = vecMulVec s s) ∨
        (∃ π : Equiv.Perm (Fin 3),
          R = (!![1, -1, 0; -1, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).submatrix π π) ∨
        R = !![1, -1 / 2, -1 / 2; -1 / 2, 1, -1 / 2; -1 / 2, -1 / 2, 1]) ∧
      ({M : Matrix (Fin 3) (Fin 3) ℝ | M.rank = 1 ∧ ∃ s : Fin 3 → ℝ,
        (∀ i, s i = -1 ∨ s i = 1) ∧
        s ≠ ones 3 ∧ s ≠ -ones 3 ∧ M = vecMulVec s s}).ncard = 3 ∧
      (Set.range (fun π : Equiv.Perm (Fin 3) =>
        (!![1, -1, 0; -1, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).submatrix π π)).ncard = 3 ∧
      ({M : Matrix (Fin 3) (Fin 3) ℝ | NaturalDomain M ∧ pearson M = M}).ncard = 7 := by exact_reverting @Proofs.CFP.complete_three_dimensional_classification.solution

end FixedPoints.CFP
