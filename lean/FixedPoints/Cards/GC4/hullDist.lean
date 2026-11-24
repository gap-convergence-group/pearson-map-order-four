-- generated from card 01a1c6cd-990f-7a98-9f07-e5468568bf39
-- statement-hash: sha256v2:84e9c9d03e6ddeb20f83fc938ee6727551e545607d93a1dffe8ace88c2114a20
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def hullDist :
    ∀ (n : ℕ), Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun n R =>
      Real.sqrt (sInf {t | ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ t = α ⬝ᵥ R *ᵥ α})

end FixedPoints.GC4
