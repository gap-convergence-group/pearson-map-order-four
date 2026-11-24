-- generated from card 01a1a024-348e-7207-98fa-adb83b29f451
-- statement-hash: sha256v2:518147c47b786c8af94e986324607d623e0b92dde8a8e6add9c4bca0fcaf6221
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def IsPlanarMetric :
    Matrix (Fin 4) (Fin 2) ℝ → Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop :=
    fun X R M =>
      X.rank = 2 ∧ (∀ i, ∑ j, X i j ^ 2 = 1) ∧ M.PosDef ∧
        ∀ i j, R i j = (X i ⬝ᵥ M *ᵥ X j) /
          (Real.sqrt (X i ⬝ᵥ M *ᵥ X i) * Real.sqrt (X j ⬝ᵥ M *ᵥ X j))

end FixedPoints.GC4
