-- generated from card 01a12a3b-2413-7e74-8d36-1fde3293eea3
-- statement-hash: sha256v2:e11616c5aac9169eb2da2940e3e5218d706cedb0f2c65435ed15be47a17fc731
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.complete_four_dimensional_fixed_point_classification

open Matrix

namespace FixedPoints.FPC

theorem complete_four_dimensional_fixed_point_classification :
    ∀ (_hp : 2 ≤ (4 : ℕ))
      (_hc : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
        33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0)
      (S₄ : Set (Matrix (Fin 4) (Fin 4) ℝ))
      (_hS₄ : S₄ = {M | ∃ s : Fin 4 → ℝ,
        (∀ i, s i = -1 ∨ s i = 1) ∧ s ≠ ones 4 ∧ s ≠ -ones 4 ∧
          M = vecMulVec s s}),
      (FixedPointSet 4 =
        FPC.A ∪ S₄ ∪ FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) ∪
          {FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V) ∧
      List.Pairwise Disjoint
        [FPC.A, S₄, FPC.Orb FPC.Q, FPC.Orb (FPC.W FPC.cStar),
          {FPC.T}, FPC.Orb FPC.U, FPC.Orb FPC.V] ∧
      (∀ π : Equiv.Perm (Fin 4),
        ContinuousOn (fun u : ℝ => (CFP.R u).submatrix π π) (Set.Icc (1 / 3 : ℝ) 1)) ∧
      S₄.ncard = 7 ∧
      (FPC.Orb FPC.Q).ncard = 6 ∧
      (FPC.Orb (FPC.W FPC.cStar)).ncard = 12 ∧
      ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)).ncard = 1 ∧
      (FPC.Orb FPC.U).ncard = 4 ∧
      (FPC.Orb FPC.V).ncard = 6 ∧
      (FixedPointSet 4 \ FPC.A).ncard = 36 ∧
      (∀ M : FixedPointSet 4,
        IsOpen ({M} : Set (FixedPointSet 4)) ↔
          (M : Matrix (Fin 4) (Fin 4) ℝ) ∉ FPC.A) := by exact_reverting @Proofs.FPC.complete_four_dimensional_fixed_point_classification.solution

end FixedPoints.FPC
