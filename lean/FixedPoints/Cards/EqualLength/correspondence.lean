-- generated from card 01a0dd3e-2396-7d96-ac2f-682a1aa4075e
-- statement-hash: sha256v2:25e9dea29e8111cee02008450bce9d9d21b3a583d8c2a4727857afc15871c54a
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.EqualLength.correspondence

open Matrix Filter Topology

namespace FixedPoints.EqualLength

theorem correspondence :
    ∀ {p : ℕ} (hp : 2 ≤ p) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1), (∀ Q, Admissible (p - r) Q → R (p - r) Q ∈ FixedPointSet p ∧ (R (p - r) Q).rank = r ∧ EqualRowLengths (R (p - r) Q)) ∧ ∀ S : Matrix (Fin p) (Fin p) ℝ, S ∈ FixedPointSet p → S.rank = r → EqualRowLengths S → ∃! Q, Admissible (p - r) Q ∧ S = R (p - r) Q := by exact_reverting @Proofs.EqualLength.correspondence.solution

end FixedPoints.EqualLength
