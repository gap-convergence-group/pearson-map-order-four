-- generated from card 01a1c8f3-395a-76ba-bdfe-872b84a3e4b2
-- statement-hash: sha256v2:47a8821688ce7dcbe0894286ac2550daeecdb7a1a5d034ba79e8954c63ae6780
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
import FixedPoints.Proofs.GC4.limit_in_c_iff_start_in_c

namespace FixedPoints.GC4

theorem limit_in_c_iff_start_in_c :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
      (L : Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      (∀ k : ℕ, (R k).rank ≤ 2) →
      Filter.Tendsto R Filter.atTop (nhds L) →
      (L ∈ FPC.A ↔ R 0 ∈ FPC.A) ∧
        (R 0 ∈ FPC.A → ∀ k : ℕ, R k = R 0) := by exact_reverting @Proofs.GC4.limit_in_c_iff_start_in_c.solution

end FixedPoints.GC4
