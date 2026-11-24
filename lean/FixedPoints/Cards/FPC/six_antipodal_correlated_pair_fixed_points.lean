-- generated from card 01a12a3b-2410-7fc7-a94b-22cca46d20d1
-- statement-hash: sha256v2:1057a582134f6dbd94afc77684ff4415e77f1aa245fad803231c1a4036ce7123
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.six_antipodal_correlated_pair_fixed_points

open Matrix

namespace FixedPoints.FPC

theorem six_antipodal_correlated_pair_fixed_points :
    ∀ (_hp : 2 ≤ (4 : ℕ)),
      (FPC.Orb FPC.V).ncard = 6 ∧
      ∀ R : Matrix (Fin 4) (Fin 4) ℝ, R ∈ FPC.Orb FPC.V →
        R ∈ FixedPointSet 4 ∧
        (∀ i : Fin 4, 0 < rowLen R i) ∧
        R.rank = 3 ∧
        ∃ (a b c : Fin 3 → ℝ) (π : Equiv.Perm (Fin 4)),
          a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ c ⬝ᵥ c = 1 ∧
          a ⬝ᵥ b = 0 ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = (1 / 3 : ℝ) ∧
          ∀ i j : Fin 4,
            R (π i) (π j) = (![a, -a, b, c] i) ⬝ᵥ (![a, -a, b, c] j) := by exact_reverting @Proofs.FPC.six_antipodal_correlated_pair_fixed_points.solution

end FixedPoints.FPC
