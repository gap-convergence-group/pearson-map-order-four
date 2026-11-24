-- generated from card 01a12a3b-256b-7b6d-89a4-c448e214856c
-- statement-hash: sha256v2:03d656c9f0fa020b338c2b7ba671df093bcb424ecb2b313e65b8e03a83b2248f
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.CFP.natural_domain_rank_forward_invariance

open Matrix

namespace FixedPoints.CFP

theorem natural_domain_rank_forward_invariance :
    ∀ (p : ℕ), 2 ≤ p →
      (∀ R : Matrix (Fin p) (Fin p) ℝ,
        (R.PosSemidef ∧ ∀ i : Fin p, R i i = 1) →
          ((∃ (i : Fin p) (c : ℝ), ∀ j : Fin p, R i j = c) ↔ R = onesMat p)) ∧
      ({R : Matrix (Fin p) (Fin p) ℝ |
          R.PosSemidef ∧ (∀ i : Fin p, R i i = 1) ∧ ∀ i : Fin p, 0 < rowLen R i} =
        {R : Matrix (Fin p) (Fin p) ℝ | NaturalDomain R}) ∧
      (∀ R : Matrix (Fin p) (Fin p) ℝ, NaturalDomain R →
        (pearson R).rank = (R * H p).rank ∧
        (R * H p).rank ≤ min R.rank (p - 1) ∧
        NaturalDomain (pearson R)) ∧
      (∀ R : Matrix (Fin p) (Fin p) ℝ, R ∈ FixedPointSet p → R.det = 0) ∧
      (∀ R : Matrix (Fin p) (Fin p) ℝ, NaturalDomain R →
        ∀ n : ℕ, NaturalDomain ((pearson^[n]) R) ∧
          ∀ i : Fin p, 0 < rowLen ((pearson^[n]) R) i) := by exact_reverting @Proofs.CFP.natural_domain_rank_forward_invariance.solution

end FixedPoints.CFP
