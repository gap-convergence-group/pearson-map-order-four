-- generated from card 01a12a3b-259f-775c-b6eb-ecc655accbef
-- statement-hash: sha256v2:4ca24610e11488aa99cdd1f3ffdd4a6dfb1c42ea5839a31d0598f645b7ec2557
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.CFP.unbalanced_four_dimensional_continuum_fixed_points

open Matrix
open scoped BigOperators

namespace FixedPoints.CFP

theorem unbalanced_four_dimensional_continuum_fixed_points :
    ∀ (v : ℝ → ℝ) (X : ℝ → Matrix (Fin 4) (Fin 2) ℝ),
      (∀ u ∈ Set.Icc (1 / 3 : ℝ) 1,
        v u = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3) →
      (∀ u ∈ Set.Icc (1 / 3 : ℝ) 1,
        X u = !![u, Real.sqrt (1 - u ^ 2);
                 u, -Real.sqrt (1 - u ^ 2);
                 -v u, Real.sqrt (1 - (v u) ^ 2);
                 -v u, -Real.sqrt (1 - (v u) ^ 2)]) →
      ContinuousOn CFP.R (Set.Icc (1 / 3 : ℝ) 1) ∧
      Set.InjOn CFP.R (Set.Icc (1 / 3 : ℝ) 1) ∧
      ∀ u ∈ Set.Icc (1 / 3 : ℝ) 1,
        CFP.R u = X u * (X u)ᵀ ∧
        (∀ i : Fin 4, ∑ j : Fin 2, (X u i j) ^ 2 = 1) ∧
        (X u)ᵀ * H 4 * X u = (u + v u) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        0 < (u + v u) ^ 2 ∧
        CFP.R u ∈ CFP.CorrelationMatrices 4 ∧
        (CFP.R u).rank = 2 ∧
        (∀ i : Fin 4, 0 < rowLenSq (CFP.R u) i) ∧
        (∀ i j : Fin 4,
          0 < Real.sqrt (rowLenSq (CFP.R u) i * rowLenSq (CFP.R u) j)) ∧
        CFP.C (CFP.R u) = CFP.R u ∧
        (X u)ᵀ *ᵥ ones 4 = ![2 * (u - v u), 0] ∧
        (u ≠ 1 / Real.sqrt 2 → (X u)ᵀ *ᵥ ones 4 ≠ 0) ∧
        ((X u)ᵀ *ᵥ ones 4 = 0 ↔ u = 1 / Real.sqrt 2) := by exact_reverting @Proofs.CFP.unbalanced_four_dimensional_continuum_fixed_points.solution

end FixedPoints.CFP
