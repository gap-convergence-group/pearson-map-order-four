-- generated from card 01a1a024-34b7-7e1b-82e6-7ef13132e77e
-- statement-hash: sha256v2:a65a3b08a97cf5ef84f75d461c79dd767ae309b06fff93b471321cdbf3bcc03f
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def HasNonnegKernelRelation :
    Matrix (Fin 4) (Fin 4) ℝ → Prop :=
    fun R => ∃ α : Fin 4 → ℝ, α ≠ 0 ∧ (∀ i, 0 ≤ α i) ∧ R *ᵥ α = 0

end FixedPoints.GC4
