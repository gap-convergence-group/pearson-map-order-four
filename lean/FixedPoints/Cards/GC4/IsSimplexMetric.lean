-- generated from card 01a1a024-34c3-7287-957c-5950b6b1de8a
-- statement-hash: sha256v2:056eebe124ceae59c78e8d9d8b03d603da71654e6364f5469e496a105e5c13cd
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def IsSimplexMetric :
    Matrix (Fin 4) (Fin 3) ℝ → Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop :=
    fun X R M =>
      IsRegularSimplexMatrix X ∧ M.PosDef ∧
        R = diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) * (X * M * Xᵀ) *
          diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹)

end FixedPoints.GC4
