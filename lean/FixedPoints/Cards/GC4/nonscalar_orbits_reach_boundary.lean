-- generated from card 01a1a024-34c9-778a-a7e9-0d7f75eff78b
-- statement-hash: sha256v2:aa9a1bb0d98b3dffe2b749258d824a39dedb4066eb924bbe0e8a2d57406c3a69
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
import FixedPoints.Proofs.GC4.nonscalar_orbits_reach_boundary

open Matrix Filter Topology

namespace FixedPoints.GC4

theorem nonscalar_orbits_reach_boundary :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
      (X : Matrix (Fin 4) (Fin 3) ℝ)
      (M : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      GC4.IsLegalOrbit R →
      (∀ k : ℕ, GC4.IsSimplexMetric X (R k) (M k)) →
      (¬ ∃ c : ℝ, M 0 = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) →
      Tendsto (fun k : ℕ => GC4.conditionNumber (M k)) atTop atTop →
      GC4.ApproachesLowerDimBoundary R 4 ∧
        ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by exact_reverting @Proofs.GC4.nonscalar_orbits_reach_boundary.solution

end FixedPoints.GC4
