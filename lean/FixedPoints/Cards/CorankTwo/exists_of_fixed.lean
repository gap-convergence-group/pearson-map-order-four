-- generated from card 01a0dd3e-22f0-7d24-aefd-59e080f7e221
-- statement-hash: sha256v2:0a86ffdb397ace7b6d8b427152cf139c498fc372f925f346bb5d275c7aa09f1f
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.CorankTwo.exists_of_fixed

open Matrix Filter Topology

namespace FixedPoints.CorankTwo

theorem exists_of_fixed :
    ∀ {p : ℕ} (hp : 3 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ) (hS : S ∈ FixedPointSet p) (hrank : S.rank = p - 2) (heq : EqualRowLengths S), ∃ v, Admissible v ∧ S = R v := by exact_reverting @Proofs.CorankTwo.exists_of_fixed.solution

end FixedPoints.CorankTwo
