-- generated from card 01a0dd3e-1fc9-74e8-8ce5-b01d5a3fcee5
-- statement-hash: sha256v2:dffdf9cd5adde3e2c24d2c68c270531c86bb33faad572cbab3e322ba6f56d61a
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints

def NaturalDomain :
    ∀ {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ), Prop :=
    fun {p} R =>
      R.PosSemidef ∧ (∀ i, R i i = 1) ∧ R ≠ onesMat p

end FixedPoints
