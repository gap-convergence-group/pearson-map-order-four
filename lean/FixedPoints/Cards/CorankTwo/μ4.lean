-- generated from card 01a0dd3e-1fdb-7992-8fc5-f90294ba6458
-- statement-hash: sha256v2:0d3ed01dfbeb3186034c67ea922d29fb2bd5bcabe57eb0091756ab80e2d9da79
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.CorankTwo

noncomputable def μ4 :
    ∀ {p : ℕ} (v : Fin p → ℝ), ℝ :=
    fun {p} v =>
      ∑ i, v i ^ 4

end FixedPoints.CorankTwo
