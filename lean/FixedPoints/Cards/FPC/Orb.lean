-- generated from card 01a12a3b-23e5-7fa1-af56-fb1f92506143
-- statement-hash: sha256v2:6869b3a034b9cada28777e860107268bf97c543bcefe75cb10a79385cae132df
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.FPC

def Orb :
    Matrix (Fin 4) (Fin 4) ℝ → Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    fun A => {M | ∃ π : Equiv.Perm (Fin 4), M = A.submatrix π π}

end FixedPoints.FPC
