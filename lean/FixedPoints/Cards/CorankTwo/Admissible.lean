-- generated from card 01a0dd3e-1fda-7cf9-a764-ef71a6cfc7d0
-- statement-hash: sha256v2:607ff7d496167d316fc1a256f0c9fb4ccf284c5c6f59e6d9017991d1a2fbf33d
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.CorankTwo

def Admissible :
    ∀ {p : ℕ} (v : Fin p → ℝ), Prop :=
    fun {p} v =>
      ∑ i, v i = 0 ∧ ∑ i, v i ^ 2 = 1 ∧ ∑ i, v i ^ 3 = 0

end FixedPoints.CorankTwo
