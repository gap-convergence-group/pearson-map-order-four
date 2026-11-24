-- generated from card 01a12a3b-24b6-7076-a482-bf5518ab2740
-- statement-hash: sha256v2:4468b936bea0ad8c453a06ee1010dc1ee2db1e414d59e76a38feb33687e969ea
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.uniform_centered_row_length_bounds

open Matrix

namespace FixedPoints.CFP

theorem uniform_centered_row_length_bounds :
    ∀ (u v : ℝ) (X : Matrix (Fin 4) (Fin 2) ℝ),
      u ∈ Set.Icc (1 / 3 : ℝ) 1 →
      v = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 →
      X = !![u, Real.sqrt (1 - u ^ 2);
             u, -Real.sqrt (1 - u ^ 2);
             -v, Real.sqrt (1 - v ^ 2);
             -v, -Real.sqrt (1 - v ^ 2)] →
      |u - v| ≤ (2 / 3 : ℝ) ∧
      ∀ i : Fin 4,
        (16 / 9 : ℝ) ≤ rowLen (X * Xᵀ) i ^ 2 ∧
        rowLen (X * Xᵀ) i ^ 2 = (u + v) ^ 2 ∧
        (u + v) ^ 2 ≤ 2 := by exact_reverting @Proofs.CFP.uniform_centered_row_length_bounds.solution

end FixedPoints.CFP
