-- generated from card 01a1c6cd-9912-77da-8786-5cbd8476e273
-- statement-hash: sha256v2:1a76c6e323cea8d1de63cf79450366fa16f17147174947f1e71b9013c59a915e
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
import FixedPoints.Proofs.GC4.invariant_axis

open Matrix Topology

namespace FixedPoints.GC4

theorem invariant_axis :
    ∀ (c : ℝ), -1 ≤ c → c ≤ 1 →
      NaturalDomain (GC4.antipodalForm 0 0 c) ∧
      pearson (GC4.antipodalForm 0 0 c) =
        GC4.antipodalForm 0 0 ((6 * c - 1 - c ^ 2) / (3 * c ^ 2 - 2 * c + 3)) ∧
      (6 * c - 1 - c ^ 2) / (3 * c ^ 2 - 2 * c + 3) - c =
        ((1 - c ^ 2) * (3 * c - 1)) / (3 * c ^ 2 - 2 * c + 3) ∧
      (-1 ≤ c → c < (1 / 3 : ℝ) →
        ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
          GC4.IsLegalOrbit R → R 0 = GC4.antipodalForm 0 0 c →
            Filter.Tendsto R Filter.atTop (nhds (GC4.antipodalForm 0 0 (-1)))) ∧
      ((1 / 3 : ℝ) < c → c ≤ 1 →
        ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
          GC4.IsLegalOrbit R → R 0 = GC4.antipodalForm 0 0 c →
            Filter.Tendsto R Filter.atTop (nhds (GC4.antipodalForm 0 0 1))) ∧
      GC4.antipodalForm 0 0 (1 / 3) = FPC.V ∧
      GC4.antipodalForm 0 0 1 = FPC.Q ∧
      GC4.antipodalForm 0 0 (-1) ∈ FPC.Orb (GC4.curveC 0) := by exact_reverting @Proofs.GC4.invariant_axis.solution

end FixedPoints.GC4
