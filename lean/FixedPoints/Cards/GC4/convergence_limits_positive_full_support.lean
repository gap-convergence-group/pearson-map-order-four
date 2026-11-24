-- generated from card 01a1cb28-f582-722e-923e-7bfdd47c2ef8
-- statement-hash: sha256v2:08b643bbf66f25966e78bc8bfd67df8aada512c5956d06200161bdf6a92015ce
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
import FixedPoints.Cards.CFP.C
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.D
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.T
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Coords
import LeanistCards
import FixedPoints.Proofs.GC4.convergence_limits_positive_full_support

open Matrix Topology

namespace FixedPoints.GC4

theorem convergence_limits_positive_full_support :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      (∀ k, (R k).rank = 3 ∧
        ∃ w : Fin 4 → ℝ,
          LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
          ∀ i, 0 < w i) →
      (∃ L ∈ FixedPointSet 4, Filter.Tendsto R Filter.atTop (nhds L)) ∧
      (¬ (GC4.IsStationary R ∧ R 0 = FPC.T) →
        ∃ L ∈ FixedPointSet 4,
          Filter.Tendsto R Filter.atTop (nhds L) ∧
          (L.rank ≤ 2 ∨ L ∈ FPC.Orb FPC.V ∨ L ∈ FPC.Orb FPC.U)) := by exact_reverting @Proofs.GC4.convergence_limits_positive_full_support.solution

end FixedPoints.GC4
