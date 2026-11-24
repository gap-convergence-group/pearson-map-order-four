-- generated from card 01a12a3b-24f8-7298-b8b4-612431e96f03
-- statement-hash: sha256v2:730edc6ee5c21d2b34520069ea908f86b320854dfc1fef78dda4b4551aa2f867
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.admissibility_four_point_branch

open Matrix

namespace FixedPoints.CFP

theorem admissibility_four_point_branch :
    ∀ (u v a b : ℝ) (X : Matrix (Fin 4) (Fin 2) ℝ),
      u ∈ Set.Icc (1 / 3 : ℝ) 1 →
      v = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 →
      a = Real.sqrt (1 - u ^ 2) →
      b = Real.sqrt (1 - v ^ 2) →
      X = !![u, a; u, -a; -v, b; -v, -b] →
      v ∈ Set.Icc (1 / 3 : ℝ) 1 ∧
      0 ≤ 12 - 8 * u ^ 2 ∧
      (0 ≤ 1 - u ^ 2 ∧ 0 ≤ a ∧ a ^ 2 = 1 - u ^ 2) ∧
      (0 ≤ 1 - v ^ 2 ∧ 0 ≤ b ∧ b ^ 2 = 1 - v ^ 2) ∧
      (X * Xᵀ).PosSemidef ∧
      (∀ i : Fin 4, (X * Xᵀ) i i = 1) ∧
      ∀ i : Fin 4, 0 < rowLen (X * Xᵀ) i := by exact_reverting @Proofs.CFP.admissibility_four_point_branch.solution

end FixedPoints.CFP
