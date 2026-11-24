-- generated from card 01a1c6cd-9914-774f-99f2-654d1316612d
-- statement-hash: sha256v2:83e5998d96180d5e352e9319b19454c39a860525ee1c53bce87a5aeed0d0e71d
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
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
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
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
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.GC4Coords
import LeanistCards
import FixedPoints.Proofs.GC4.support_three_limit_not_q_or_t

open Matrix Topology

namespace FixedPoints.GC4

theorem support_three_limit_not_q_or_t :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      ¬ GC4.IsStationary R →
      (∀ k : ℕ, (R k).rank = 3 ∧
        ∃ w : Fin 4 → ℝ,
          LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
          GC4.HasPositiveSupport w 3) →
      (∀ L : Matrix (Fin 4) (Fin 4) ℝ,
        L ∈ FPC.Orb FPC.U → ¬ Filter.Tendsto R Filter.atTop (nhds L)) ∧
      ¬ Filter.Tendsto R Filter.atTop (nhds FPC.T) := by exact_reverting @Proofs.GC4.support_three_limit_not_q_or_t.solution

end FixedPoints.GC4
