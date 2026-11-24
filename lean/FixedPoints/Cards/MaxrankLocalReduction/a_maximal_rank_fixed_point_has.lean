-- generated from card 01a0e698-bfb2-79ea-9b7b-a1ec45024bc1
-- statement-hash: sha256v2:c38beb0cf6ae833e7537a574e7204e9e09266a10755272e97b931af0d041767a
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.MaxrankLocalReduction.a_maximal_rank_fixed_point_has

namespace FixedPoints.MaxrankLocalReduction

theorem a_maximal_rank_fixed_point_has :
    ∀ {p : ℕ} (hp : 1 ≤ p)
        {R : Matrix (Fin p) (Fin p) ℝ}
        (hR : R ∈ FixedPointSet p) (hrank : R.rank = p - 1)
        (G : Group.Data p) (hGrouped : G.GroupedByRowLength R)
        (hsize : ∀ a : Fin G.s, 1 ≤ G.size a),
      ∃ a : Fin G.s,
        (G.localP a).rank = G.size a - 1 ∧
        (∀ b : Fin G.s, (G.localP b).rank = G.size b - 1 → b = a) ∧
        (∀ b : Fin G.s, b ≠ a → (G.localP b).rank = G.size b) := by exact_reverting @Proofs.MaxrankLocalReduction.a_maximal_rank_fixed_point_has.solution

end FixedPoints.MaxrankLocalReduction
