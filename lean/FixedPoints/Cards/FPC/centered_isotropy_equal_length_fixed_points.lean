-- generated from card 01a12a3b-2584-7952-83ea-79b6a97ff5b3
-- statement-hash: sha256v2:409912c7433e9fc7cd27bcbafde3983bfd5be7b2dc05ad948b991daed0e569ba
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.FPC.centered_isotropy_equal_length_fixed_points

open Matrix
open scoped BigOperators

namespace FixedPoints.FPC

theorem centered_isotropy_equal_length_fixed_points :
    ∀ (p r : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r)
        (X : Matrix (Fin p) (Fin r) ℝ)
        (R : Matrix (Fin p) (Fin p) ℝ)
        (hrows : ∀ i : Fin p, ∑ j : Fin r, X i j ^ 2 = 1)
        (hR : R = X * Xᵀ),
      (∀ lam : ℝ, 0 < lam →
        Xᵀ * H p * X = lam • (1 : Matrix (Fin r) (Fin r) ℝ) →
          Rᵀ = R ∧ NaturalDomain R ∧
          (∀ i : Fin p, 0 < rowLen R i) ∧
          pearson R = R ∧ R.rank = r ∧
          (∀ i : Fin p, rowLen R i ^ 2 = lam)) ∧
      (∀ d : ℝ, X.rank = r →
        (∀ i : Fin p, 0 < rowLen R i) →
        pearson R = R →
        (∀ i : Fin p, rowLen R i = d) →
          Xᵀ * H p * X = d ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) ∧
      (X.rank = r →
        ((R ∈ FixedPointSet p ∧ EqualRowLengths R) ↔
          ∃ lam : ℝ, 0 < lam ∧
            Xᵀ * H p * X = lam • (1 : Matrix (Fin r) (Fin r) ℝ))) := by exact_reverting @Proofs.FPC.centered_isotropy_equal_length_fixed_points.solution

end FixedPoints.FPC
