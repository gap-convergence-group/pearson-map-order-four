-- generated from card 01a1a024-348a-7318-9322-a485861afb7a
-- statement-hash: sha256v2:f00cfd6aec08ce5c8a7f77adf3d79e3792b70984d4c277fb755317749d0bf4fe
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def AreGramVectors :
    ∀ {n : ℕ}, Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin n) ℝ → Prop :=
    fun {_} R Y => R = Y * Yᵀ ∧ ∀ i, ∑ j, Y i j ^ 2 = 1

end FixedPoints.GC4
