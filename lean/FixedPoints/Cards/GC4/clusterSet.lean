-- generated from card 01a1a024-347c-7a27-802c-42cbdff979f5
-- statement-hash: sha256v2:7a37203e9e7c3ccc132f0ef48efbb700120aaf675f91560f00e3dbf3192effd9
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def clusterSet :
    (ℕ → Matrix (Fin 4) (Fin 4) ℝ) → Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    fun R => ⋂ N : ℕ, closure (R '' Set.Ici N)

end FixedPoints.GC4
