-- generated from card 01a12a3b-24df-7ef5-b3d6-9fe05c30799a
-- statement-hash: sha256v2:c8b184b9e2f3aba79bfdcf9679d5f19b073f809a5ad1d240a4817fffa0ff252c
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.complex_criterion_centered_planar_isotropy

open Matrix
open scoped BigOperators

namespace FixedPoints.CFP

theorem complex_criterion_centered_planar_isotropy :
    ∀ (p : ℕ) (hp : 2 ≤ p) (θ : Fin p → ℝ)
      (z : Fin p → ℂ) (hz : ∀ j, z j = Complex.exp (Complex.I * (θ j : ℂ)))
      (X : Matrix (Fin p) (Fin 2) ℝ)
      (hX : ∀ j, X j = ![Real.cos (θ j), Real.sin (θ j)])
      (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M = Xᵀ * H p * X)
      (F : ℂ) (hF : F = (∑ j, z j ^ 2) - (1 / (p : ℂ)) * (∑ j, z j) ^ 2),
      F.re = M 0 0 - M 1 1 ∧
      F.im = 2 * M 0 1 ∧
      (F = 0 ↔
        M = ((1 / 2 : ℝ) * ((p : ℝ) - (1 / (p : ℝ)) * ‖∑ j, z j‖ ^ 2)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by exact_reverting @Proofs.CFP.complex_criterion_centered_planar_isotropy.solution

end FixedPoints.CFP
