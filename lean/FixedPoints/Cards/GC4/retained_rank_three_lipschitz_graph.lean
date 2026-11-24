-- generated from card 01a1d5db-2fa9-70c6-aa69-bb832f721b29
-- statement-hash: sha256v2:29299fab2a1db6054d82a0e7e41daea2fc2d0444521fb1f674720b8f1bdba051
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Cards.CFP.C
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.D
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.T
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.GC4.allOnesMatrix
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.clusterSet
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.gramOf
import FixedPoints.Cards.GC4.gramScatter
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.isolatedFixedPoints
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.K4
import FixedPoints.Cards.GC4.mu
import FixedPoints.Cards.GC4.nu
import FixedPoints.Cards.GC4.rankTwoFixedSets
import FixedPoints.Cards.GC4.relabel
import FixedPoints.Cards.GC4.rownorm
import FixedPoints.Cards.GC4.schurChart
import FixedPoints.Cards.GC4.schurEntries
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.FPCDefs
import FixedPoints.GC4Coords
import FixedPoints.GC4Defs
import LeanistCards
import FixedPoints.Proofs.GC4.retained_rank_three_lipschitz_graph

open Matrix

namespace FixedPoints.GC4

theorem retained_rank_three_lipschitz_graph :
    ∀ (N : Matrix (Fin 4) (Fin 4) ℝ) (u : ℕ),
      ((N ∈ FPC.Orb FPC.V ∧ u = 3) ∨
        (N ∈ FPC.Orb FPC.U ∧ u = 4) ∨
        (N = FPC.T ∧ u = 5)) →
      ∃ (W : Set (Fin 6 → ℝ)) (v₀ : Fin 6 → ℝ) (B : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ))
        (lam : Fin 6 → ℝ) (I J : Finset (Fin 6)) (K : ℝ),
        IsOpen W ∧
        W ⊆ GC4.coordDomain ∧
        v₀ ∈ W ∧
        N = GC4.corrOfVec v₀ ∧
        (∀ (z : Fin 6 → ℝ) (i : Fin 6),
          B (fderiv ℝ GC4.coordMap v₀ z) i = lam i * B z i) ∧
        I.card = u ∧
        (∀ i : Fin 6, i ∈ I ↔ 1 < |lam i|) ∧
        J.card = 5 - u ∧
        (∀ j ∈ J, 0 < |lam j| ∧ |lam j| < 1) ∧
        ∀ p ∈ W, ∀ q ∈ W,
          (GC4.corrOfVec p).det = 0 →
          (GC4.corrOfVec q).det = 0 →
          (∀ k : ℕ, GC4.coordMap^[k] p ∈ W) →
          (∀ k : ℕ, GC4.coordMap^[k] q ∈ W) →
          ∀ i : Fin 6, |p i - q i| ≤ K * ∑ j ∈ J, |B p j - B q j| := by exact_reverting @Proofs.GC4.retained_rank_three_lipschitz_graph.solution

end FixedPoints.GC4
