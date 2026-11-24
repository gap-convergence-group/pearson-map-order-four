-- generated from card 01a0f130-f6fd-7f16-8afd-7b4ee836c479
-- statement-hash: sha256v2:c2784978ffefd445357b6d760c1a0ae0df40fea6faa266a06a6b15cdf7cb2054
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.Goal.every_d_i_is_positive_on

open Matrix

namespace FixedPoints.Goal

theorem every_d_i_is_positive_on :
    ∀ (p : ℕ) (hp : 1 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
      (hR : NaturalDomain R), ∀ i : Fin p, 0 < rowLen R i := by exact_reverting @Proofs.Goal.every_d_i_is_positive_on.solution

end FixedPoints.Goal
