-- generated from card 01a2067e-72dd-7127-bba8-b4317c9dc31f
-- statement-hash: sha256v2:eccb8314f17a8a1d69f2ff7eebe0d99a583831a0d475d726efc902c3b21660a8
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.GC4NormalForm
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.SignFixed
import LeanistCards
import FixedPoints.Proofs.GC4.countable_cover_retaining_nbhds

open Matrix
open scoped ContDiff

namespace FixedPoints.GC4

theorem countable_cover_retaining_nbhds :
    ∀ (_ : Unit),
      ∃ W : ℕ → Set (Fin 6 → ℝ),
        (∀ j, IsOpen (W j) ∧ W j ⊆ GC4.coordDomain) ∧
        (∀ M : Matrix (Fin 4) (Fin 4) ℝ,
          NaturalDomain M → pearson M = M → M ∉ GC4.SignFixed →
          ∃ j, ∃ v ∈ W j, M = GC4.corrOfVec v) ∧
        ∀ j, ∃ v₀ ∈ W j,
          NaturalDomain (GC4.corrOfVec v₀) ∧ pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ ∧
          GC4.corrOfVec v₀ ∉ GC4.SignFixed ∧
          (GC4.RankThreeRetainingNbhd v₀ (W j) ∨ GC4.RankTwoRetainingNbhd v₀ (W j)) := by exact_reverting @Proofs.GC4.countable_cover_retaining_nbhds.solution

end FixedPoints.GC4
