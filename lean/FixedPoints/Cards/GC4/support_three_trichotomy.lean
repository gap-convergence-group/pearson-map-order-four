-- generated from card 01a1fcca-fdb2-76e1-a72c-4280299c0564
-- statement-hash: sha256v2:25537253c91a221d675919ebe4b54949669521a73af83bc92a3323c5d87445ae
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.FPCDefs
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.U
import LeanistCards
import FixedPoints.Proofs.GC4.support_three_trichotomy

open Matrix Topology

namespace FixedPoints.GC4

theorem support_three_trichotomy :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
        (hLegal : GC4.IsLegalOrbit R)
        (hSector : ∀ k, (R k).rank = 3 ∧
          ∃ w : Fin 4 → ℝ, GC4.HasPositiveSupport w 3 ∧ w 3 = 0 ∧
            LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w}),
      ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
        Filter.Tendsto R Filter.atTop (nhds L) ∧ L ∈ FixedPointSet 4 ∧
        ∃! i : Fin 3,
          ![(R 0 ∈ FPC.Orb FPC.U ∧ ∀ k, R k = R 0),
            (¬ GC4.IsStationary R ∧ L.rank = 3 ∧ L ∈ FPC.Orb FPC.V),
            (¬ GC4.IsStationary R ∧ L.rank ≤ 2)] i := by exact_reverting @Proofs.GC4.support_three_trichotomy.solution

end FixedPoints.GC4
