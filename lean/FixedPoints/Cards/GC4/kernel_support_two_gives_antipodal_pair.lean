-- generated from card 01a1a024-34a8-7b9b-859f-61590a2fe038
-- statement-hash: sha256v2:4da14197bc05c3cd10d5e56e76773e85a1464842a0465b93277cc4c5bebb1937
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
import FixedPoints.Proofs.GC4.kernel_support_two_gives_antipodal_pair

open Matrix

namespace FixedPoints.GC4

theorem kernel_support_two_gives_antipodal_pair :
    ∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ)
        (Y : Matrix (Fin 4) (Fin n) ℝ) (w : Fin 4 → ℝ),
      R ∈ CFP.CorrelationMatrices 4 →
      R.rank = 3 →
      GC4.AreGramVectors R Y →
      LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} →
      0 < w 0 → 0 < w 1 → w 2 = 0 → w 3 = 0 →
      R *ᵥ w = 0 →
      Y 0 = -Y 1 := by exact_reverting @Proofs.GC4.kernel_support_two_gives_antipodal_pair.solution

end FixedPoints.GC4
