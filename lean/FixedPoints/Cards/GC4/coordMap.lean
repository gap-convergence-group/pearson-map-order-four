-- generated from card 01a1c6cd-990a-78c3-ad32-7efad48f19c0
-- statement-hash: sha256v2:d7a0fb504e0a54f711e635409bbfce6038959a231317da1c9135535578cf1cf9
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Defs
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def coordMap :
    (Fin 6 → ℝ) → (Fin 6 → ℝ) :=
    fun v =>
      ![pearson (corrOfVec v) 0 1, pearson (corrOfVec v) 0 2, pearson (corrOfVec v) 0 3,
        pearson (corrOfVec v) 1 2, pearson (corrOfVec v) 1 3, pearson (corrOfVec v) 2 3]

end FixedPoints.GC4
