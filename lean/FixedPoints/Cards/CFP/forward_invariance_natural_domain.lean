-- generated from card 01a12a3b-2499-7610-8c28-4dc2f8b493a1
-- statement-hash: sha256v2:be2d1f77588f3161171ab262f42f77b8b154bd474f35d6f4df032d8a138ec89d
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.forward_invariance_natural_domain

namespace FixedPoints.CFP

theorem forward_invariance_natural_domain :
    ∀ (p : ℕ), 2 ≤ p →
      (∀ R : Matrix (Fin p) (Fin p) ℝ,
        NaturalDomain R → NaturalDomain (pearson R)) ∧
      (∀ R₀ : Matrix (Fin p) (Fin p) ℝ, NaturalDomain R₀ →
        ∃ R : ℕ → Matrix (Fin p) (Fin p) ℝ,
          R 0 = R₀ ∧
          (∀ n : ℕ, R (n + 1) = pearson (R n)) ∧
          (∀ n : ℕ, NaturalDomain (R n) ∧
            ∀ i : Fin p, 0 < rowLen (R n) i)) := by exact_reverting @Proofs.CFP.forward_invariance_natural_domain.solution

end FixedPoints.CFP
