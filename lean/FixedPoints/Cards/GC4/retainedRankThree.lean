-- generated from card 01a20791-1599-7a2a-9dba-25749c0c61ab
-- statement-hash: sha256v2:f39c27ba9477abaa65d4cb1e76a6d2244a0d87751ef553103bbd5c2d65f58ece
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.GC4.stratumV3
import FixedPoints.Cards.GC4.coordMap
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def retainedRankThree :
    ∀ (W : Set (Fin 6 → ℝ)), Set (Fin 6 → ℝ) :=
    fun W =>
      {p | p ∈ W ∧ p ∈ stratumV3 ∧ ∀ k : ℕ, coordMap^[k] p ∈ W}

end FixedPoints.GC4
