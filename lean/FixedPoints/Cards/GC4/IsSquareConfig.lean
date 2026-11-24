-- generated from card 01a1a024-34d7-76ab-99ed-29806eaf9f8c
-- statement-hash: sha256v2:e631a32886d288bccc442f3f3a166a0cf8670302a5c328d7cfed29a7648f941d
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.GC4.gramOf
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def IsSquareConfig :
    Matrix (Fin 4) (Fin 4) ℝ → Prop :=
    fun R => ∃ (n : ℕ) (u v : Fin n → ℝ),
      u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧ R ∈ FPC.Orb (gramOf ![u, -u, v, -v])

end FixedPoints.GC4
