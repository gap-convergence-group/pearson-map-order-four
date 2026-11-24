-- generated from card 01a1a024-34a5-703d-8663-c242ba399ad2
-- statement-hash: sha256v2:3ff7483e911ace1dc8b746f1d0ffaa2766e2d07b19320fb37107d83d29cec795
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def HasPositiveSupport :
    (Fin 4 → ℝ) → ℕ → Prop :=
    fun w s => (∀ i, 0 ≤ w i) ∧ {i | 0 < w i}.ncard = s

end FixedPoints.GC4
