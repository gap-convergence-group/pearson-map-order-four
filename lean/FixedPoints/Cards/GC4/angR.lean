-- generated from card 01a20791-1597-7977-92a5-f09579073ee9
-- statement-hash: sha256v2:bc4c100421e29e9f9d8a0ec1617ebc77acc69aea88fc60a70ff895af92c9bcff
-- Do not edit. Change the card and regenerate.
import FixedPoints.GC4Angular
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def angR :
    ∀ (w : Fin 6 → ℝ), Matrix (Fin 4) (Fin 4) ℝ :=
    fun w =>
      angX w * (angX w)ᵀ + angZ * angE w * angZᵀ

end FixedPoints.GC4
