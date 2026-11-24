-- generated from card 01a12a3b-240d-700d-8f89-0c34925ca09a
-- statement-hash: sha256v2:b8f8e3b0532c7f769ab973b9511661784df78c078207b00e7cbf8a39c4ce7b25
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.four_triangle_orthogonal_point_fixed_points

open Matrix

namespace FixedPoints.FPC

theorem four_triangle_orthogonal_point_fixed_points :
    ∀ (_hp : 2 ≤ (4 : ℕ)),
      (FPC.Orb FPC.U).ncard = 4 ∧
      ∀ R : Matrix (Fin 4) (Fin 4) ℝ, R ∈ FPC.Orb FPC.U →
        R.rank = 3 ∧
        R ∈ FixedPointSet 4 ∧
        (∀ i : Fin 4, 0 < rowLen R i) ∧
        ∀ (n : ℕ) (X : Matrix (Fin 4) (Fin n) ℝ), R = X * Xᵀ →
          ∃ π : Equiv.Perm (Fin 4),
            (∀ i : Fin 4, X i ⬝ᵥ X i = 1) ∧
            X (π 0) + X (π 1) + X (π 2) = 0 ∧
            (∀ i j : Fin 3, i ≠ j →
              X (π i.castSucc) ⬝ᵥ X (π j.castSucc) = (-1 / 2 : ℝ)) ∧
            (∀ i : Fin 3, X (π i.castSucc) ⬝ᵥ X (π 3) = 0) := by exact_reverting @Proofs.FPC.four_triangle_orthogonal_point_fixed_points.solution

end FixedPoints.FPC
