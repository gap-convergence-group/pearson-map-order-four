-- generated from card 01a1a024-348d-70a7-b7fb-f8e9ca636807
-- statement-hash: sha256v2:bbfe1c008c4f50db596fabb27ad47520fdcfefb122de8f12ac6c21bd1091de97
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def rownorm :
    ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ :=
    fun {_ _} A => Matrix.of fun i j => A i j / Real.sqrt (∑ k, A i k ^ 2)

end FixedPoints.GC4
