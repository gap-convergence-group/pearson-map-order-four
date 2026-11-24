-- generated from card 01a1c8fc-8976-7d0e-9020-427ca7bd7402
-- statement-hash: sha256v2:1cad334e0c34d6f6711892ba546d5bca214ef803ebacef7ab61b93b2ea8c4302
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
import FixedPoints.Proofs.GC4.rank_kernel_after_step

open Matrix

namespace FixedPoints.GC4

theorem rank_kernel_after_step :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
      NaturalDomain R →
      R.rank = 3 →
      LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} →
      ones 4 ⬝ᵥ w ≠ 0 →
      (pearson R).rank = 3 ∧
        LinearMap.ker (pearson R).mulVecLin = Submodule.span ℝ {D R *ᵥ w} := by exact_reverting @Proofs.GC4.rank_kernel_after_step.solution

end FixedPoints.GC4
