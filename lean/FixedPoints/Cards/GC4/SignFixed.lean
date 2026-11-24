-- generated from card 01a1a024-3482-79d5-b1ae-43ee19d96797
-- statement-hash: sha256v2:1e97689c816983d3737442b11afcddefd37bfa7ae52497eb392df908bf08106f
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def SignFixed :
    Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    {M | ∃ s : Fin 4 → ℝ,
      (∀ i, s i = -1 ∨ s i = 1) ∧ s ≠ ones 4 ∧ s ≠ -ones 4 ∧ M = vecMulVec s s}

end FixedPoints.GC4
