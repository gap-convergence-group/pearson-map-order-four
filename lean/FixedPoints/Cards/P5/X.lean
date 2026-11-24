-- generated from card 01a0dd3e-1fd2-71d8-93b8-aa48e03d704b
-- statement-hash: sha256v2:ade6900d0181be4cb8b18476df52f8a55c0fc4ab1de40e84482cea11d5c0e774
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.P5.u
import FixedPoints.Cards.P5.v
import LeanistCards

open Matrix

namespace FixedPoints.P5

noncomputable def X :
    ∀ (t c : ℝ), Matrix (Fin 5) (Fin 3) ℝ :=
    fun t c =>
      !![u t c, Real.sqrt (1 - u t c ^ 2), 0;
      u t c, -Real.sqrt (1 - u t c ^ 2), 0;
      -v t c, Real.sqrt (1 - v t c ^ 2), 0;
      -v t c, -Real.sqrt (1 - v t c ^ 2), 0;
      c, 0, Real.sqrt (1 - c ^ 2)]

end FixedPoints.P5
