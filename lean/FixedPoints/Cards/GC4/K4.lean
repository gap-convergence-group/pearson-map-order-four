-- generated from card 01a1a024-3478-7abb-9458-d3e930ece1e9
-- statement-hash: sha256v2:be18ccc9eb08a5537cdda8c3726336db981ea211c598ff21df9c4a733c99faaf
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.CFP.CorrelationMatrices
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def K4 :
    Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    {R | R ∈ CFP.CorrelationMatrices 4 ∧ ∃ i j : Fin 4, i < j ∧ R i j ≤ 3 / 4}

end FixedPoints.GC4
