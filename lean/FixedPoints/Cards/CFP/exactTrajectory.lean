-- generated from card 01a12a3b-24fb-7ced-962b-bab581e0934e
-- statement-hash: sha256v2:ac0405a539a2cb16772356cb9ed03ea324bc27a9736dcef6b768e1a2ba419393
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards

open Matrix

namespace FixedPoints.CFP

noncomputable def exactTrajectory :
    Fin 101 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun k =>
      let Rstar : Matrix (Fin 4) (Fin 4) ℝ :=
        !![1, 1, -1 / 3, -1 / 3; 1, 1, -1 / 3, -1 / 3;
           -1 / 3, -1 / 3, 1, -7 / 9; -1 / 3, -1 / 3, -7 / 9, 1]
      (FixedPoints.pearson^[k.val]) Rstar

end FixedPoints.CFP
