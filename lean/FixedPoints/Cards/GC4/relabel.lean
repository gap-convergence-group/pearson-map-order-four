-- generated from card 01a1d5d9-cf1b-78f4-aade-f786b9e88de4
-- statement-hash: sha256v2:5a2b950079a8814ef1e8adb4c3a96b986f112ca6609424a2b31c9203dc9e2d67
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.GC4.corrOfVec
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def relabel :
    Equiv.Perm (Fin 4) → (Fin 6 → ℝ) → (Fin 6 → ℝ) :=
    fun σ v =>
      ![corrOfVec v (σ 0) (σ 1), corrOfVec v (σ 0) (σ 2), corrOfVec v (σ 0) (σ 3),
        corrOfVec v (σ 1) (σ 2), corrOfVec v (σ 1) (σ 3), corrOfVec v (σ 2) (σ 3)]

end FixedPoints.GC4
