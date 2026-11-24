-- generated from card 01a1a024-34b6-7f1e-83d1-f212df25548f
-- statement-hash: sha256v2:52b6a3f0e2eb500d3a12f8eac4ede8aefc96c85714f0a223754aed2efc25c6f1
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def mu :
    Matrix (Fin 4) (Fin 4) ℝ → ℝ :=
    fun R => Real.sqrt (sInf {t | ∃ α : Fin 4 → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ t = α ⬝ᵥ R *ᵥ α})

end FixedPoints.GC4
