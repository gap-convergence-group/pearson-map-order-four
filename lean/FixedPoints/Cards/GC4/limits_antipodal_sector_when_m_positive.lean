-- generated from card 01a1a024-34b1-7985-9c15-0d124d4cc22c
-- statement-hash: sha256v2:3bd2027dcb5825f24494944dee66c3f5bc783f080e7d39ffec11304be0c8ca38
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
import FixedPoints.Proofs.GC4.limits_antipodal_sector_when_m_positive

open Matrix Filter Topology

namespace FixedPoints.GC4

theorem limits_antipodal_sector_when_m_positive :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (a b c : ℕ → ℝ),
      GC4.IsLegalOrbit R →
      (∀ k, R k ∈ GC4.antipodalSector) →
      (∀ k, R k ∈ FPC.Orb (GC4.antipodalForm (a k) (b k) (c k))) →
      0 < GC4.antipodalMax (a 0) (b 0) →
      Tendsto (fun k => GC4.antipodalMax (a k) (b k)) atTop (nhds (1 : ℝ)) ∧
        ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
          Tendsto R atTop (nhds L) ∧
            (L ∈ FPC.Orb (FPC.W FPC.cStar) ∨ L ∈ GC4.SignFixed) := by exact_reverting @Proofs.GC4.limits_antipodal_sector_when_m_positive.solution

end FixedPoints.GC4
