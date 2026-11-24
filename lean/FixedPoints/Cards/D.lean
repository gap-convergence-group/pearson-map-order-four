-- generated from card 01a0dd3e-1fcc-748f-9088-e5839fd61b2a
-- statement-hash: sha256v2:9d8cc763482425efd28b3f581394f74a12ad2bdc0d83bba49185a1301e878191
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.rowLen
import LeanistCards

open Matrix

namespace FixedPoints

noncomputable def D :
    ∀ {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ), Matrix (Fin p) (Fin p) ℝ :=
    fun {p} R =>
      diagonal (rowLen R)

end FixedPoints
