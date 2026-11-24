-- generated from card 01a1a024-34b3-724b-946a-3f80d7d60285
-- statement-hash: sha256v2:8839f660105ad936bd95bfc21b23028e3bbfd09b40da9c749189b4048b818d5a
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.GC4.clusterSet
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def ApproachesLowerDimBoundary :
    (ℕ → Matrix (Fin 4) (Fin 4) ℝ) → ℕ → Prop :=
    fun R s => ∀ L ∈ clusterSet R, L.rank ≤ 2 ∨
      (L.rank = 3 ∧ ∃ w : Fin 4 → ℝ, w ≠ 0 ∧ L *ᵥ w = 0 ∧ (∀ i, 0 ≤ w i) ∧ {i | 0 < w i}.ncard < s)

end FixedPoints.GC4
