-- generated from card 01a1d5d9-cf1c-7c24-af90-e6ea17b4caa8
-- statement-hash: sha256v2:a80b670b1fb1a3d9edec4bf626e82a291ff2ddc37c3d4e284240a3cf0f2e72bf
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.GC4.schurEntries
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def schurChart :
    Matrix (Fin 3) (Fin 6) ℝ → (Fin 6 → ℝ) → (Fin 6 → ℝ) :=
    fun L p =>
      ![(L.mulVec p) 0, (L.mulVec p) 1, (L.mulVec p) 2,
        schurEntries p 0, schurEntries p 1, schurEntries p 2]

end FixedPoints.GC4
