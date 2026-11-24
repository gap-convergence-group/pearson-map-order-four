import FixedPoints.Defs
import FixedPoints.GC4NormalForm
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.retained_orbits_lipschitz_graph_angular
import FixedPoints.Helpers.N4.CountableCover

/-! Proof of card `countable_cover_retaining_nbhds` (01a2067e-72dd).

Manuscript `global_convergence_n4`, L4219–L4221: the non-sign fixed points are covered by
countably many small neighbourhoods, each a retaining neighbourhood of one non-sign fixed point,
of the kind of card 2fa9 at `P`, `Q`, `T` and of card 72da at the rank-two fixed points.

* Each non-sign fixed point has such a neighbourhood (`Helpers.N4CountableCover.local_nbhd`):
  the classification of the fixed points of order four sorts it into rank three (`Orb V`, `Orb U`,
  `T`; card 2fa9) or rank two (`A`, `Orb Q`, `Orb W(c*)`; cards 72d2, 72d6 and 72da, with the
  derivative `L = Dc⁻¹ ∘ D ∘ Dc` from the local inverse of the chart).
* Countably many suffice: `ℝ⁶` is second countable, so the open cover has a countable subcover
  (Lindelöf), which is reindexed by `ℕ` (`Helpers.N4CountableCover.countable_cover`). The draft
  argues by compactness (finite subcover); the countable subcover is all the statement needs.
-/

open Matrix
open scoped ContDiff

namespace FixedPoints.Proofs.GC4.countable_cover_retaining_nbhds

open FixedPoints FixedPoints.GC4

theorem solution :
    ∀ (_ : Unit),
      ∃ W : ℕ → Set (Fin 6 → ℝ),
        (∀ j, IsOpen (W j) ∧ W j ⊆ GC4.coordDomain) ∧
        (∀ M : Matrix (Fin 4) (Fin 4) ℝ,
          NaturalDomain M → pearson M = M → M ∉ GC4.SignFixed →
          ∃ j, ∃ v ∈ W j, M = GC4.corrOfVec v) ∧
        ∀ j, ∃ v₀ ∈ W j,
          NaturalDomain (GC4.corrOfVec v₀) ∧ pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ ∧
          GC4.corrOfVec v₀ ∉ GC4.SignFixed ∧
          (GC4.RankThreeRetainingNbhd v₀ (W j) ∨ GC4.RankTwoRetainingNbhd v₀ (W j)) := by
  intro _
  exact Helpers.N4CountableCover.countable_cover
    FixedPoints.GC4.retained_orbits_lipschitz_graph_angular

end FixedPoints.Proofs.GC4.countable_cover_retaining_nbhds
