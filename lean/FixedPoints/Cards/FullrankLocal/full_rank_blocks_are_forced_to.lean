-- generated from card 01a0e698-bfa9-7aa8-8d29-b42c59878fdb
-- statement-hash: sha256v2:d0cdf353400e61f6b489ec369ff32da0946eea2fea0af9b31a0c2105d6aedf0f
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.FullrankLocal.full_rank_blocks_are_forced_to

open Matrix BigOperators

namespace FixedPoints.FullrankLocal

theorem full_rank_blocks_are_forced_to :
    ∀ (n : ℕ) (hn : 0 < n)
      (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (w : Fin n → ℝ),
      IsOrthProj P →
      P.rank = n →
      t = ∑ i, ((P *ᵥ ones n) i) ^ 2 →
      w = (Real.sqrt t)⁻¹ • (P *ᵥ ones n) →
      P = 1 ∧ t = (n : ℝ) ∧ w = (Real.sqrt (n : ℝ))⁻¹ • ones n := by exact_reverting @Proofs.FullrankLocal.full_rank_blocks_are_forced_to.solution

end FixedPoints.FullrankLocal
