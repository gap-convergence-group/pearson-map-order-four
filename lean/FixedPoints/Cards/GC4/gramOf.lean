-- generated from card 01a1a024-3484-7383-8e0e-3e8d4644fbbf
-- statement-hash: sha256v2:6dfc80cd312f3ac316c00d4575f636c6918cd6a92e095774aa166aa1308f81de
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def gramOf :
    ∀ {n : ℕ}, (Fin 4 → Fin n → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
    fun {_} v => Matrix.of fun i j => v i ⬝ᵥ v j

end FixedPoints.GC4
