-- generated from card 01a1a024-34ca-7188-9850-7bbcdb23fe10
-- statement-hash: sha256v2:91e1ac1dec75b574918101cca1b330c97f6c93aac3efc168da01804baa614614
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def nu :
    Matrix (Fin 4) (Fin 4) ℝ → ℝ :=
    fun R => by
      classical
      exact if h : R.IsHermitian then h.eigenvalues₀ ⟨2, by simp⟩ else 0

end FixedPoints.GC4
