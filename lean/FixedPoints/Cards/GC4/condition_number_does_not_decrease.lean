-- generated from card 01a1a024-34c6-777f-81fe-0eb49ae0c409
-- statement-hash: sha256v2:f6200a0a4605294fcbf5e8589e0ee07e0021683e1de4703c684d26cb3888f228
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
import LeanistCards
import FixedPoints.Proofs.GC4.condition_number_does_not_decrease

open Matrix

namespace FixedPoints.GC4

theorem condition_number_does_not_decrease :
    ∀ (X : Matrix (Fin 4) (Fin 3) ℝ)
        (R : Matrix (Fin 4) (Fin 4) ℝ)
        (M M' : Matrix (Fin 3) (Fin 3) ℝ),
      GC4.IsSimplexMetric X R M →
      GC4.IsSimplexMetric X (pearson R) M' →
      GC4.conditionNumber M ≤ GC4.conditionNumber M' ∧
        (GC4.conditionNumber M' = GC4.conditionNumber M →
          ∃ c : ℝ, 0 < c ∧ M = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by exact_reverting @Proofs.GC4.condition_number_does_not_decrease.solution

end FixedPoints.GC4
