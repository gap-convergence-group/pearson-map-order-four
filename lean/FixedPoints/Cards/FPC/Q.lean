-- generated from card 01a12a3b-23e8-7b51-9596-a52420add92d
-- statement-hash: sha256v2:c8d99c23a231e6ab021fa8d78d37801d4584c86e7a468bc1d77b495a274059ca
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.FPC

noncomputable def Q :
    Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1]

end FixedPoints.FPC
