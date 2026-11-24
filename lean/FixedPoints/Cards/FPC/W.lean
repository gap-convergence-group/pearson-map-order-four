-- generated from card 01a12a3b-23eb-7706-a98b-7d8e2d7509e7
-- statement-hash: sha256v2:e62416750d0da011029771c0fa56aa82511c645a8fd05153fb65bae2b3f272a3
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.FPC

noncomputable def W :
    ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun c => !![1, c, c, -c; c, 1, 1, -1; c, 1, 1, -1; -c, -1, -1, 1]

end FixedPoints.FPC
