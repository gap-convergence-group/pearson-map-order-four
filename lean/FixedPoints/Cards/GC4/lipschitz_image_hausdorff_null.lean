-- generated from card 01a2067e-72dc-7769-bb06-67dd1b95a0c6
-- statement-hash: sha256v2:d56869d7b34790bc0f9b5369ab7e781047480cda10ed15c1323625d310623a57
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards
import FixedPoints.Proofs.GC4.lipschitz_image_hausdorff_null

open MeasureTheory

namespace FixedPoints.GC4

theorem lipschitz_image_hausdorff_null :
    ∀ (d : ℕ), d < 5 →
      ∀ (A : Set (Fin d → ℝ)) (Γ : (Fin d → ℝ) → (Fin 6 → ℝ)),
        LocallyLipschitzOn A Γ →
        μH[5] (Γ '' A) = 0 := by exact_reverting @Proofs.GC4.lipschitz_image_hausdorff_null.solution

end FixedPoints.GC4
