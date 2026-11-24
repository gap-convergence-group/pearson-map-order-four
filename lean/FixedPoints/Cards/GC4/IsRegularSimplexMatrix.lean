-- generated from card 01a1a024-34c2-77cb-8d36-7a70ba23a0dd
-- statement-hash: sha256v2:4960a6275657bea684c79abe8b9266b400ead1605a66159af6d7e743e8ba806c
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def IsRegularSimplexMatrix :
    Matrix (Fin 4) (Fin 3) ℝ → Prop :=
    fun X => (∀ i, ∑ j, X i j ^ 2 = 1) ∧ ∀ i j, i ≠ j → ∑ k, X i k * X j k = -1 / 3

end FixedPoints.GC4
