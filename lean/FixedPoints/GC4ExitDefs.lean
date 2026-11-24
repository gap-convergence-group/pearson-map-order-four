import FixedPoints.Base

/-! The draft's "first-exit point" in Lemma `exit`, under the reading the author chose on
2026-11-04: the reading of the proof (main.tex L1167 to L1177), not only the conditions listed
in the lemma (L406).

A point `L` is a first-exit point of the orbit `R` from `U`, relative to the target set `K`, when
it is a limit of first exits: there are visit times `n j`, increasing, whose points approach `K`.
From each visit the orbit stays in `U` up to a first later time `e j` at which it lies outside
`U`, and `R (e j)` tends to `L`.

"Approaching `K`" is written topologically, as eventually entering every open set that contains
`K`. For the compact target sets of the draft this is the same as distance to `K` tending to 0,
and it needs no norm on matrices. The definition says nothing about `L` being fixed, being in the
cluster set, or lying in `V \ U`; the lemma states those separately.
-/

open Matrix

namespace FixedPoints.GC4

/-- `L` is a first-exit point of the orbit `R` from `U`, relative to the target set `K`: a limit of
first exits from `U` after visits that approach `K` (main.tex L1167 to L1177). -/
def IsFirstExitPoint (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (K U : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (L : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ n e : ℕ → ℕ, StrictMono n ∧
    (∀ W : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen W → K ⊆ W → ∀ᶠ j in Filter.atTop, R (n j) ∈ W) ∧
    (∀ j, n j < e j ∧ R (e j) ∉ U ∧ ∀ k, n j ≤ k → k < e j → R k ∈ U) ∧
    Filter.Tendsto (fun j => R (e j)) Filter.atTop (nhds L)

end FixedPoints.GC4
