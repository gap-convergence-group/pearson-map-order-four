-- generated from card 01a12a3b-2407-78ef-ad3b-2c312e3cad0f
-- statement-hash: sha256v2:87ebb5de199df0e09ff7111199cd1e0efcf775fc2c54a570b24ea84b0a5a3092
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.twelve_nonorthogonal_two_line_fixed_points

open Matrix

namespace FixedPoints.FPC

theorem twelve_nonorthogonal_two_line_fixed_points :
    ∀ (_hp : 2 ≤ (4 : ℕ))
      (_hc : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
        33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0),
      (FPC.Orb (FPC.W FPC.cStar)).ncard = 12 ∧
      ∀ R : Matrix (Fin 4) (Fin 4) ℝ, R ∈ FPC.Orb (FPC.W FPC.cStar) →
        R ∈ FixedPointSet 4 ∧
        R.rank = 2 ∧
        (∀ i : Fin 4, 0 < rowLen R i) ∧
        ¬ EqualRowLengths R ∧
        ∃ a b : Fin 2 → ℝ,
          a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧
          a ⬝ᵥ b = FPC.cStar ∧ a ⬝ᵥ b ≠ 0 ∧
          ∃ π : Equiv.Perm (Fin 4),
            ∀ i j : Fin 4,
              R (π i) (π j) = (![a, b, b, -b] i) ⬝ᵥ (![a, b, b, -b] j) := by exact_reverting @Proofs.FPC.twelve_nonorthogonal_two_line_fixed_points.solution

end FixedPoints.FPC
