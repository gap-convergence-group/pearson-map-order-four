-- generated from card 01a12a3b-2595-7b7b-a075-5b2a72650cbd
-- statement-hash: sha256v2:b4fd1f01759d7bacc9be3311af5c90808c62c9276615393ed489f5733ecde358
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.H
import LeanistCards

open Matrix

namespace FixedPoints.FPC

noncomputable def reconstruct :
    ∀ {p r : ℕ}, Matrix (Fin p) (Fin r) ℝ → Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ :=
    by
      classical
      exact fun {p r} U D =>
        let K := Uᵀ * FixedPoints.H p * U
        let E := Uᵀ * D * U
        if h : ∃ Ystar : Matrix (Fin r) (Fin r) ℝ,
            Filter.Tendsto (FixedPoints.PosEq.Y K E) Filter.atTop (nhds Ystar)
        then U * FixedPoints.PosEq.G K (Classical.choose h) * Uᵀ
        else 0

end FixedPoints.FPC
