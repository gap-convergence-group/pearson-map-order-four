-- generated from card 01a0e698-bf4a-72a7-9cdb-740f82f30f13
-- statement-hash: sha256v2:cda73ca346d7697d19fbc13f322257f1d5ac10c8acdc4780c021738c0de73165
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.CoreData
import LeanistCards
import FixedPoints.Proofs.SignedExistence.existence_of_a_fixed_point_with

open Matrix

namespace FixedPoints.SignedExistence

theorem existence_of_a_fixed_point_with :
    ∀ (p s : ℕ) (grp : Fin p → Fin s) (σ : Fin p → ℝ),
      Function.Surjective grp →
      (∀ i, σ i = -1 ∨ σ i = 1) →
      ((∃ R : Matrix (Fin p) (Fin p) ℝ,
          R ∈ FixedPointSet p ∧
          R.rank = s ∧
          ∀ (a : Fin s) (i j : Fin p),
            grp i = a → grp j = a → R i j = σ i * σ j) ↔
        ∃ (a : Fin s) (i j : Fin p),
          grp i = a ∧ grp j = a ∧ σ i = 1 ∧ σ j = -1) := by exact_reverting @Proofs.SignedExistence.existence_of_a_fixed_point_with.solution

end FixedPoints.SignedExistence
