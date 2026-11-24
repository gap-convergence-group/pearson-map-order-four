-- generated from card 01a0e698-bf6b-70cb-a87b-52e541151193
-- statement-hash: sha256v2:88ffc2e6fd5c1a2f54cdbbdf4738bc919d582c14dff04b7fdea7322077897d77
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.AllEqualLengthQuadraticAtlas.the_degenerate_l_0_case_yields

namespace FixedPoints.AllEqualLengthQuadraticAtlas

theorem the_degenerate_l_0_case_yields :
    ∀ (p r : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) (hrp : r ≤ p - 1)
      (hl : p - r - 1 = 0) (R : Matrix (Fin p) (Fin p) ℝ),
      (∃ Q : Matrix (Fin p) (Fin p) ℝ,
        EqualLength.Admissible (p - r) Q ∧ R = EqualLength.R (p - r) Q) ↔
      R = ((p : ℝ) / ((p : ℝ) - 1)) • H p := by exact_reverting @Proofs.AllEqualLengthQuadraticAtlas.the_degenerate_l_0_case_yields.solution

end FixedPoints.AllEqualLengthQuadraticAtlas
