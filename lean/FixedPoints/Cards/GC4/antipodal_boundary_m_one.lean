-- generated from card 01a1c8f3-3963-76ee-a40e-43a1e33fc681
-- statement-hash: sha256v2:3cd3c60ef91997b2e49742e22a08a64f6e30ec907a9edb69a167969de42e507c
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
import FixedPoints.Proofs.GC4.antipodal_boundary_m_one

open Matrix Topology

namespace FixedPoints.GC4

theorem antipodal_boundary_m_one :
    ∀ (a b c : ℕ → ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ k : ℕ, GC4.antipodalForm (a k) (b k) (c k) ∈ CFP.CorrelationMatrices 4) →
      Filter.Tendsto (fun k => GC4.antipodalForm (a k) (b k) (c k))
        Filter.atTop (nhds L) →
      Filter.Tendsto (fun k => GC4.antipodalMax (a k) (b k))
        Filter.atTop (nhds (1 : ℝ)) →
      ((L 0 2 = 1 ∨ L 0 2 = -1) ∨ (L 0 3 = 1 ∨ L 0 3 = -1)) ∧
        L.rank ≤ 2 := by exact_reverting @Proofs.GC4.antipodal_boundary_m_one.solution

end FixedPoints.GC4
