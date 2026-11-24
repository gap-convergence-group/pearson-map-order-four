-- generated from card 01a1a024-348b-7a4a-aed8-d82e63bbfaf3
-- statement-hash: sha256v2:9e7f9304bd817df74c09f3e83529bbed7d4ab70b4b5b0b6e5eaf4be4bc72f358
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.H
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def gramScatter :
    ∀ {n : ℕ}, Matrix (Fin 4) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun {_} Y => Yᵀ * H 4 * Y

end FixedPoints.GC4
