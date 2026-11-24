-- generated from card 01a12a3b-23ee-797d-93b9-34761db2ac85
-- statement-hash: sha256v2:0b3304b68a70448923fcaab7cbf89a944d4e515d9b8d8f45ab85a217d9823b7c
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.FPC

noncomputable def T :
    Matrix (Fin 4) (Fin 4) ℝ :=
    (4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 / 3 : ℝ) • FixedPoints.onesMat 4

end FixedPoints.FPC
