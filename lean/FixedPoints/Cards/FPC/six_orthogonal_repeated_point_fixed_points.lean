-- generated from card 01a12a3b-2404-7bcc-a9f1-93ae76ad49d4
-- statement-hash: sha256v2:f606dbd259d59151390ce57081fb4e5a1886f46696acacf7a8b3a3723e04a294
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.six_orthogonal_repeated_point_fixed_points

open Matrix

namespace FixedPoints.FPC

theorem six_orthogonal_repeated_point_fixed_points :
    ∀ (_hp : (2 : ℕ) ≤ 4),
      (FPC.Orb FPC.Q).ncard = 6 ∧
      ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), R ∈ FPC.Orb FPC.Q →
        R ∈ FixedPointSet 4 ∧
        (∀ i : Fin 4, 0 < rowLen R i) ∧
        R.rank = 2 ∧
        ∀ (r : ℕ) (X : Matrix (Fin 4) (Fin r) ℝ), R = X * Xᵀ →
          ∃ (π : Equiv.Perm (Fin 4)) (a b : Fin r → ℝ),
            a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧
            X (π 0) = a ∧ X (π 1) = -a ∧ X (π 2) = b ∧ X (π 3) = b := by exact_reverting @Proofs.FPC.six_orthogonal_repeated_point_fixed_points.solution

end FixedPoints.FPC
