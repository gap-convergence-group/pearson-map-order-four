-- generated from card 01a12972-e903-73d4-800d-9e158dca63f9
-- statement-hash: sha256v2:f57cef8d4d85c30c60336428a1873a9bfac1d17db72a2276d1edb2e5f7ae3ada
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.CorankTwo.α
import FixedPoints.Cards.CorankTwo.μ4
import LeanistCards

open Matrix

namespace FixedPoints.CorankTwo

noncomputable def R :
    ∀ {p : ℕ} (v : Fin p → ℝ), Matrix (Fin p) (Fin p) ℝ :=
    fun {p} v =>
      α v • (1 - vecMulVec v v
        + (1 / 2 : ℝ) • (vecMulVec (fun i => v i ^ 2) (ones p) + vecMulVec (ones p) (fun i => v i ^ 2))
        + (μ4 v / 4 - 9 / (4 * p)) • onesMat p)

end FixedPoints.CorankTwo
