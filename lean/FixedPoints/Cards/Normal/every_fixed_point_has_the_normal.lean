-- generated from card 01a0dd3e-2457-7443-a43f-a0e80d69f4ba
-- statement-hash: sha256v2:ad764b8178b416c7b6360f3c7a902d3884f2610187d7e7760c5f3dbbb8e3de50
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.Normal.every_fixed_point_has_the_normal

open Matrix

namespace FixedPoints.Normal

theorem every_fixed_point_has_the_normal :
    ∀ {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ},
      R ∈ FixedPointSet p →
        ∃ B : Group.Data p,
          B.GroupedByRowLength R ∧ R.rank = ∑ a : Fin B.s, (B.P a).rank := by exact_reverting @Proofs.Normal.every_fixed_point_has_the_normal.solution

end FixedPoints.Normal
