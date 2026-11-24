-- generated from card 01a0dd3e-1fe0-7ba3-ad1d-1bf559686072
-- statement-hash: sha256v2:0c075086908da1012a67a96f67310c9ae0a019286c7147443f74cd5d7ad4b00d
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.EqualLength

noncomputable def μ :
    ∀ {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ), ℝ :=
    fun {p} Q =>
      qd Q ⬝ᵥ qd Q

end FixedPoints.EqualLength
