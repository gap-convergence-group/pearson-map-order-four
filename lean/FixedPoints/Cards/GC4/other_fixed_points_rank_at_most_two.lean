-- generated from card 01a1a024-34a2-7227-a496-7c633e0b7f28
-- statement-hash: sha256v2:dfc9e2dc5fb600bdb490717fa5e38d107eb5f27eb9f5a079ad0857e009e70f98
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
import FixedPoints.Proofs.GC4.other_fixed_points_rank_at_most_two

open Matrix

namespace FixedPoints.GC4

theorem other_fixed_points_rank_at_most_two :
    ∀ R : Matrix (Fin 4) (Fin 4) ℝ,
      (R ∈ FPC.A →
        NaturalDomain R ∧ pearson R = R ∧ R.rank = 2) ∧
      ((R ∈ FPC.Orb FPC.Q ∨ R ∈ FPC.Orb (FPC.W FPC.cStar)) →
        NaturalDomain R ∧ pearson R = R ∧ R.rank = 2 ∧
          ∀ Y : Matrix (Fin 4) (Fin 2) ℝ,
            GC4.AreGramVectors R Y →
              ∀ c : ℝ, GC4.gramScatter Y ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (R ∈ GC4.SignFixed →
        NaturalDomain R ∧ pearson R = R ∧ R.rank = 1 ∧
          R ∈ frontier (CFP.CorrelationMatrices 4)) := by exact_reverting @Proofs.GC4.other_fixed_points_rank_at_most_two.solution

end FixedPoints.GC4
