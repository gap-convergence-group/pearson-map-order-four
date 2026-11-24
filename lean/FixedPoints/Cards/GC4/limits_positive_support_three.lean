-- generated from card 01a1c8f3-3968-7f79-93a5-bbf8efcf6c6e
-- statement-hash: sha256v2:d23d3867fd971cf1d784066b9c43f1885340841e14db4aeb4304be731af9c074
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.FPCDefs
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.K4
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.allOnesMatrix
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.clusterSet
import FixedPoints.Cards.GC4.gramOf
import FixedPoints.Cards.GC4.gramScatter
import FixedPoints.Cards.GC4.isolatedFixedPoints
import FixedPoints.Cards.GC4.mu
import FixedPoints.Cards.GC4.nu
import FixedPoints.Cards.GC4.rankTwoFixedSets
import FixedPoints.Cards.GC4.rownorm
import FixedPoints.Cards.GC4.supportThreeVolume
import LeanistCards
import FixedPoints.Proofs.GC4.limits_positive_support_three

namespace FixedPoints.GC4

theorem limits_positive_support_three :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      ¬ GC4.IsStationary R →
      (∀ k, (R k).rank = 3) →
      (∀ k, ∃ w : Fin 4 → ℝ,
        LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
        GC4.HasPositiveSupport w 3 ∧ w 3 = 0) →
      Filter.Tendsto (fun k => GC4.supportThreeVolume (R k)) Filter.atTop (nhds 0) ∧
      ∃ L ∈ FixedPointSet 4, Filter.Tendsto R Filter.atTop (nhds L) ∧
        (L.rank ≤ 2 ∨ (L.rank = 3 ∧ L ∈ FPC.Orb FPC.V)) := by exact_reverting @Proofs.GC4.limits_positive_support_three.solution

end FixedPoints.GC4
