-- generated from card 01a1d0e0-fcea-73d2-aa89-6498a28a4e0f
-- statement-hash: sha256v2:a753bef54ced3d5f3b9e3001fe966c5bbbce76764f5d5c1f19be7e7a5196541f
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
import FixedPoints.Proofs.GC4.transfer_null_sets

open Matrix

namespace FixedPoints.GC4

theorem transfer_null_sets :
    ∀ (S : Set (Fin 6 → ℝ)) (k : ℕ),
      MeasureTheory.Measure.hausdorffMeasure (5 : ℝ) ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S) = 0 →
        MeasureTheory.volume
          {v : Fin 6 → ℝ |
            NaturalDomain (GC4.corrOfVec v) ∧
            (∀ j : ℕ, j ≤ k → NaturalDomain (pearson^[j] (GC4.corrOfVec v))) ∧
            ∃ z ∈ S, pearson^[k] (GC4.corrOfVec v) = GC4.corrOfVec z} = 0 := by exact_reverting @Proofs.GC4.transfer_null_sets.solution

end FixedPoints.GC4
