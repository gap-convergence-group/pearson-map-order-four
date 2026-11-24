-- generated from card 01a1d0e0-fce0-75f4-966c-f030d6c9f6ce
-- statement-hash: sha256v2:0e13b9d5e23d87878f5178fa26c087d41960da1b984bab38da242621f0770f43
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
import FixedPoints.Proofs.GC4.rank_three_stratum_regular_level_set

open Matrix

namespace FixedPoints.GC4

theorem rank_three_stratum_regular_level_set :
    ∀ (v : Fin 6 → ℝ),
      (GC4.corrOfVec v).PosSemidef → (GC4.corrOfVec v).rank = 3 →
        AnalyticAt ℝ (fun z : Fin 6 → ℝ => (GC4.corrOfVec z).det) v ∧
        fderiv ℝ (fun z : Fin 6 → ℝ => (GC4.corrOfVec z).det) v ≠ 0 ∧
        ∃ W : Set (Fin 6 → ℝ), IsOpen W ∧ v ∈ W ∧
          ∀ z ∈ W, ((GC4.corrOfVec z).PosSemidef ∧ (GC4.corrOfVec z).rank = 3) ↔ (GC4.corrOfVec z).det = 0 := by exact_reverting @Proofs.GC4.rank_three_stratum_regular_level_set.solution

end FixedPoints.GC4
