-- generated from card 01a1a024-34b8-78b2-9604-67c9c37a1d6e
-- statement-hash: sha256v2:53042b733b0dbfbfcfe3cee3ecf049ce209ef4a77776e68c77a94d31159292c8
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.CFP.CorrelationMatrices
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def HasMixedSignKernel :
    Matrix (Fin 4) (Fin 4) ℝ → Prop :=
    fun R => R ∈ CFP.CorrelationMatrices 4 ∧ R.rank = 3 ∧ ∃ w : Fin 4 → ℝ,
      LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} ∧ (∃ i, 0 < w i) ∧ ∃ j, w j < 0

end FixedPoints.GC4
