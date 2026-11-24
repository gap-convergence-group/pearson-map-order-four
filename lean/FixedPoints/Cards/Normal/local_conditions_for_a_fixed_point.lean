-- generated from card 01a0dd3e-2456-7600-a338-012a30bfb248
-- statement-hash: sha256v2:fbd4b5830e335c8408c6ccd5084f2b678925da84f6cbb13d132358e1b0af20cc
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.Normal.local_conditions_for_a_fixed_point

namespace FixedPoints.Normal

theorem local_conditions_for_a_fixed_point :
    ∀ {p : ℕ} (data : Group.Data p) (hValid : data.Valid),
      data.R ∈ FixedPointSet p ↔
        ∀ a : Fin data.s,
          (a ∉ data.J → ∀ i : Fin (data.size a),
            data.d a ^ 2 * data.localP a i i = 1) ∧
          (a ∈ data.J → ∀ i : Fin (data.size a),
            data.d a ^ 2 *
                (data.localP a i i - Group.dir (data.localP a) i ^ 2) +
              data.Gfull a a * Group.dir (data.localP a) i ^ 2 = 1) := by exact_reverting @Proofs.Normal.local_conditions_for_a_fixed_point.solution

end FixedPoints.Normal
