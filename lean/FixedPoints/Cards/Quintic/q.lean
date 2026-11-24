-- generated from card 01a0dd3e-1fdd-7a1f-919c-aa966c1da827
-- statement-hash: sha256v2:01e48f1e6097ef761d8edbc8979bc3105d6b26dd3682f3083c007f4fce7b2162
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix Polynomial

namespace FixedPoints.Quintic

noncomputable def q :
    ∀ (c d : ℝ), ℝ[X] :=
    fun c d =>
      X ^ 5 - C (1 / 2) * X ^ 3 + C c * X - C d

end FixedPoints.Quintic
