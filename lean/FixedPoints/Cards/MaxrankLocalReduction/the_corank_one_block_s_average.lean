-- generated from card 01a0e698-bfb3-7fd2-9e93-8914e9e4abff
-- statement-hash: sha256v2:0b1c643c404c035ec931d3eb9a74cdf83566e2aac258a00f21e5b151044ff73a
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.MaxrankLocalReduction.the_corank_one_block_s_average

namespace FixedPoints.MaxrankLocalReduction

theorem the_corank_one_block_s_average :
    ∀ {p : ℕ} (hp : 1 ≤ p)
        {R : Matrix (Fin p) (Fin p) ℝ}
        (hR : R ∈ FixedPointSet p) (hRank : R.rank = p - 1)
        (D : Group.Data p) (hD : D.GroupedByRowLength R)
        (a : Fin D.s) (hn : 1 ≤ D.size a)
        (ha : (D.localP a).rank = D.size a - 1),
        Group.mean (D.localP a) ≠ (D.size a : ℝ) := by exact_reverting @Proofs.MaxrankLocalReduction.the_corank_one_block_s_average.solution

end FixedPoints.MaxrankLocalReduction
