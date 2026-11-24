-- generated from card 01a1a024-34c4-74d6-a322-33c413baef99
-- statement-hash: sha256v2:244cd8c9f2cd34a5a16768593c7854ca164cee23ef3fa6e21e5d846147057c8c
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
import FixedPoints.Proofs.GC4.representation_over_regular_simplex

open Matrix

namespace FixedPoints.GC4

theorem representation_over_regular_simplex :
    ∀ (X : Matrix (Fin 4) (Fin 3) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsRegularSimplexMatrix X →
      R ∈ CFP.CorrelationMatrices 4 →
      R.rank = 3 →
      (∃ w : Fin 4 → ℝ, GC4.HasPositiveSupport w 4 ∧ R *ᵥ w = 0) →
      ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
        GC4.IsSimplexMetric X R M ∧
        ∀ N : Matrix (Fin 3) (Fin 3) ℝ,
          GC4.IsSimplexMetric X R N →
          ∃ c : ℝ, 0 < c ∧ N = c • M := by exact_reverting @Proofs.GC4.representation_over_regular_simplex.solution

end FixedPoints.GC4
