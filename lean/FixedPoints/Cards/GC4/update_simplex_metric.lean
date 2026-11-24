-- generated from card 01a1a024-34c5-71de-a962-0e6a8e559862
-- statement-hash: sha256v2:60e09091b31f9e0bc62d15325e51c1894f5a66454c3c74c4d56b8ecbdb7b9929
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
import FixedPoints.Proofs.GC4.update_simplex_metric

open Matrix

namespace FixedPoints.GC4

theorem update_simplex_metric :
    ∀ (X : Matrix (Fin 4) (Fin 3) ℝ)
      (R : Matrix (Fin 4) (Fin 4) ℝ)
      (M : Matrix (Fin 3) (Fin 3) ℝ),
      GC4.IsSimplexMetric X R M →
        (GC4.gramScatter
          (diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) * X)).PosDef ∧
        ∃ M' : Matrix (Fin 3) (Fin 3) ℝ,
          M' = M * GC4.gramScatter
            (diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) * X) * M ∧
          GC4.IsSimplexMetric X (pearson R) M' := by exact_reverting @Proofs.GC4.update_simplex_metric.solution

end FixedPoints.GC4
