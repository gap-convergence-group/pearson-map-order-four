-- generated from card 01a1a024-34a9-74d9-b9f5-d242cc8119f9
-- statement-hash: sha256v2:1706816315d3646b976d778b3d8071e9ffa12235ed34a4abaa54cc80719894a9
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
import FixedPoints.Proofs.GC4.matrix_form_antipodal_pair

open Matrix

namespace FixedPoints.GC4

theorem matrix_form_antipodal_pair :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ)
      (hR : R ∈ CFP.CorrelationMatrices 4)
      (hrank : R.rank = 3)
      (hkernel : ∃ w : Fin 4 → ℝ,
        LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} ∧
        GC4.HasPositiveSupport w 2),
      ∃ a b c : ℝ, R ∈ FPC.Orb (GC4.antipodalForm a b c) := by exact_reverting @Proofs.GC4.matrix_form_antipodal_pair.solution

end FixedPoints.GC4
