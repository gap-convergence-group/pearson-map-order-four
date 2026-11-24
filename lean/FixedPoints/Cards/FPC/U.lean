-- generated from card 01a12a3b-23f1-7b26-a5a0-1bd941a626d9
-- statement-hash: sha256v2:3b14fab9d8f072b8268bb4667095d0ab7bbcf7f09cf9a9194bb6dbda6af0d6be
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.FPC

noncomputable def U :
    Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, -1 / 2, -1 / 2, 0; -1 / 2, 1, -1 / 2, 0; -1 / 2, -1 / 2, 1, 0; 0, 0, 0, 1]

end FixedPoints.FPC
