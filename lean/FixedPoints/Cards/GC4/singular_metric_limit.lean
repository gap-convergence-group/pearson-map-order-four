-- generated from card 01a1a024-349e-7b05-b3d3-0a339927ca36
-- statement-hash: sha256v2:84e0431a0ca77ebd4be7fb2445eafbb3ed6d8df7d8f8e0e3e195902b8a85a2c4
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
import FixedPoints.Proofs.GC4.singular_metric_limit

open Matrix Filter Topology

namespace FixedPoints.GC4

theorem singular_metric_limit :
    ∀ (X : Matrix (Fin 4) (Fin 2) ℝ)
        (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
        (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j : Fin 4, i ≠ j →
        Submodule.span ℝ {X i} ≠ Submodule.span ℝ {X j}) →
      (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range X)) →
      GC4.IsLegalOrbit R →
      (∀ n : ℕ, GC4.IsPlanarMetric X (R n) (M n) ∧ (M n).trace = 1) →
      ∀ (φ : ℕ → ℕ) (Mlim : Matrix (Fin 2) (Fin 2) ℝ)
          (Rlim : Matrix (Fin 4) (Fin 4) ℝ),
        StrictMono φ →
        Tendsto (M ∘ φ) atTop (nhds Mlim) →
        Mlim.det = 0 →
        Tendsto (R ∘ φ) atTop (nhds Rlim) →
        ∃ (Y : Matrix (Fin 4) (Fin 2) ℝ)
          (L₁ L₂ : Submodule ℝ (Fin 2 → ℝ)),
          GC4.AreGramVectors Rlim Y ∧
          GC4.IsPlanarLine L₁ ∧ GC4.IsPlanarLine L₂ ∧
          ∀ i : Fin 4, Y i ∈ L₁ ∨ Y i ∈ L₂ := by exact_reverting @Proofs.GC4.singular_metric_limit.solution

end FixedPoints.GC4
