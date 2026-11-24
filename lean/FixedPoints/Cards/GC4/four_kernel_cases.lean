-- generated from card 01a1a024-34a7-77f2-a6e2-17e503b03fba
-- statement-hash: sha256v2:e949c8fbd4f16b7a9720d92bdeb193f322f531e77146c3ca9676f0bd6debecbe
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
import FixedPoints.Proofs.GC4.four_kernel_cases

open Matrix

namespace FixedPoints.GC4

theorem four_kernel_cases :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
      R ∈ CFP.CorrelationMatrices 4 →
      R.rank = 3 →
      LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} →
      ∃ (σ : Equiv.Perm (Fin 4)) (ε : ℝ),
        (ε = 1 ∨ ε = -1) ∧
          (GC4.HasPositiveSupport (ε • (w ∘ σ)) 2 ∨
           GC4.HasPositiveSupport (ε • (w ∘ σ)) 3 ∨
           ((∃ i : Fin 4, 0 < (ε • (w ∘ σ)) i) ∧
            (∃ j : Fin 4, (ε • (w ∘ σ)) j < 0)) ∨
           ((∀ i : Fin 4, 0 < (ε • (w ∘ σ)) i) ∧
            GC4.HasPositiveSupport (ε • (w ∘ σ)) 4)) := by exact_reverting @Proofs.GC4.four_kernel_cases.solution

end FixedPoints.GC4
