-- generated from card 01a1c6cd-9906-7477-b64c-4d18c0a389cc
-- statement-hash: sha256v2:2ff32cebf6c2a4f034923a177ac7f6b51c6626e809c7756cfcdf61062f7f1147
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def IsStationary :
    (ℕ → Matrix (Fin 4) (Fin 4) ℝ) → Prop :=
    fun R => ∀ k, R (k + 1) = R k

end FixedPoints.GC4
