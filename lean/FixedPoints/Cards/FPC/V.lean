-- generated from card 01a12a3b-23f4-773b-a3fe-1bf2ce2e82a3
-- statement-hash: sha256v2:183230a03f7a2dd6490e1cc2067b0e0f056f8a5d2d9dd187f0bbf0b34e8bd61d
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.FPC

noncomputable def V :
    Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1 / 3; 0, 0, 1 / 3, 1]

end FixedPoints.FPC
