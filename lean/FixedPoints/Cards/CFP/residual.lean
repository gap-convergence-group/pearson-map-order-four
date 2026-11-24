-- generated from card 01a12a3b-24ee-7a0d-9410-1c03d7c53f0a
-- statement-hash: sha256v2:bc3cc37bca15ece19105481ec3b510f081f5684f501b70a3acd222bbe91e1bab
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards

open Matrix

namespace FixedPoints.CFP

noncomputable def residual :
    ∀ {p : ℕ}, Matrix (Fin p) (Fin p) ℝ → ℝ :=
    fun {p} R => ‖fun i j => (FixedPoints.pearson R - R) i j‖

end FixedPoints.CFP
