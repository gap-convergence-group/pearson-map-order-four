-- generated from card 01a12a3b-23df-74ef-a9c8-0d1c1cb25f0d
-- statement-hash: sha256v2:6e22e2d6143e64d96b3dcef6db83c5cffce080bee3da815eeab394fa2db328b5
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards

open Matrix

namespace FixedPoints.CFP

noncomputable def C :
    ∀ {p : ℕ}, Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ :=
    @FixedPoints.pearson

end FixedPoints.CFP
