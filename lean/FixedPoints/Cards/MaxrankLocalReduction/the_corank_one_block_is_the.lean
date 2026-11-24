-- generated from card 01a0e698-bfb4-76db-8978-d04d6bbb2209
-- statement-hash: sha256v2:f23921976a7289b74bb3f0febdf4aa06eeb75ddc5a2d5d64d311fe460266867e
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.MaxrankLocalReduction.the_corank_one_block_is_the

open Matrix

namespace FixedPoints.MaxrankLocalReduction

theorem the_corank_one_block_is_the :
    ∀ (p : ℕ) (hp : 1 ≤ p)
        (R : Matrix (Fin p) (Fin p) ℝ)
        (hR : R ∈ FixedPointSet p) (hrank : R.rank = p - 1)
        (D : Group.Data p) (hgroup : D.GroupedByRowLength R)
        (hsize : ∀ b : Fin D.s, 1 ≤ D.size b)
        (a : Fin D.s)
        (hcorank : (D.localP a).rank = D.size a - 1)
        (hunique : ∀ b : Fin D.s,
          (D.localP b).rank = D.size b - 1 → b = a)
        (ht : Group.mean (D.localP a) ≠ (D.size a : ℝ)),
        (Group.mean (D.localP a) = 0 ∧
          D.localP a = 1 - (1 / (D.size a : ℝ)) • onesMat (D.size a)) ∨
        (0 < Group.mean (D.localP a) ∧
          Group.mean (D.localP a) < (D.size a : ℝ) ∧
          ∃ (m k : ℕ) (h : ℝ)
            (u : Fin (D.size a) → ℝ) (σ : Equiv.Perm (Fin (D.size a))),
            k < m ∧ 1 ≤ k ∧ m + k = D.size a ∧
            1 < h ∧ h < (m : ℝ) / (k : ℝ) ∧
            (∀ i : Fin (D.size a),
              u (σ i) = (if i.val < m then 1 else -h) /
                Real.sqrt ((m : ℝ) + (k : ℝ) * h ^ 2)) ∧
            D.localP a = 1 - vecMulVec u u) := by exact_reverting @Proofs.MaxrankLocalReduction.the_corank_one_block_is_the.solution

end FixedPoints.MaxrankLocalReduction
