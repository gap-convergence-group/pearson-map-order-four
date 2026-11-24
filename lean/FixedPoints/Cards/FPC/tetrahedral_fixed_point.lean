-- generated from card 01a12a3b-240a-71ac-83df-f0b721800353
-- statement-hash: sha256v2:73aa54d95aab6bdf91f3f5cacd43dc64a0274f6b797c3c88179056626215876b
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.FPC.tetrahedral_fixed_point

open Matrix
open scoped BigOperators

namespace FixedPoints.FPC

theorem tetrahedral_fixed_point :
    ∀ (_hp : 2 ≤ (4 : ℕ)),
      ({(4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (1 / 3 : ℝ) • onesMat 4} : Set (Matrix (Fin 4) (Fin 4) ℝ)).ncard = 1 ∧
      ((4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (1 / 3 : ℝ) • onesMat 4) ∈ FixedPointSet 4 ∧
      (∀ i : Fin 4, 0 < rowLen
        ((4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (1 / 3 : ℝ) • onesMat 4) i) ∧
      ((4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (1 / 3 : ℝ) • onesMat 4).rank = 3 ∧
      ∃ X : Matrix (Fin 4) (Fin 3) ℝ,
        (4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (1 / 3 : ℝ) • onesMat 4 = X * Xᵀ ∧
        (∀ i : Fin 4, ∑ k : Fin 3, (X i k) ^ 2 = 1) ∧
        AffineIndependent ℝ (fun i : Fin 4 => X i) ∧
        ∃ l : ℝ, 0 < l ∧
          ∀ i j : Fin 4, i ≠ j → ∑ k : Fin 3, (X i k - X j k) ^ 2 = l := by exact_reverting @Proofs.FPC.tetrahedral_fixed_point.solution

end FixedPoints.FPC
