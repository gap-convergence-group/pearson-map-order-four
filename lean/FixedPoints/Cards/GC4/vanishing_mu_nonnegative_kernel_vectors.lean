-- generated from card 01a1a024-34bb-7ac9-a506-728be991ba78
-- statement-hash: sha256v2:159e89e0f7e27b603c3e6f972f616836d2cc5a2bbfa1dccf00db06f1dbb24c35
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
import FixedPoints.Proofs.GC4.vanishing_mu_nonnegative_kernel_vectors

open Matrix

namespace FixedPoints.GC4

theorem vanishing_mu_nonnegative_kernel_vectors :
    ∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin n) ℝ),
      R ∈ CFP.CorrelationMatrices 4 →
      GC4.AreGramVectors R Y →
      ((0 : Fin n → ℝ) ∈ convexHull ℝ (Set.range Y) ↔ GC4.mu R = 0) ∧
        (GC4.mu R = 0 ↔ GC4.HasNonnegKernelRelation R) := by exact_reverting @Proofs.GC4.vanishing_mu_nonnegative_kernel_vectors.solution

end FixedPoints.GC4
