-- generated from card 01a1c6cd-990b-727f-acb6-559438b4bcea
-- statement-hash: sha256v2:6c7eac392ad9d447293fc6fb9e0d90fc15b9d5dd9d8196a3e26c8d9c1fd202a1
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def IsMixedSign :
    (Fin 4 → ℝ) → Prop :=
    fun w => (∃ i, 0 < w i) ∧ ∃ j, w j < 0

end FixedPoints.GC4
