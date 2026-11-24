-- generated from card 01a1a024-34a6-7671-bf05-cda6515d9496
-- statement-hash: sha256v2:1e38507c4a5230af439367267aa370f30bd742ffff2425418d267fac5140ddc4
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
import FixedPoints.Proofs.GC4.kernel_support_signs_persist

open Matrix

namespace FixedPoints.GC4

theorem kernel_support_signs_persist :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
      GC4.IsLegalOrbit R →
      (R 0).rank = 3 →
      LinearMap.ker (R 0).mulVecLin = Submodule.span ℝ {w} →
      ∃ v : ℕ → Fin 4 → ℝ,
        v 0 = w ∧
        (∀ n : ℕ, v (n + 1) = D (R n) *ᵥ v n) ∧
        ∀ n : ℕ, (∀ k : ℕ, k ≤ n → (R k).rank = 3) →
          LinearMap.ker (R n).mulVecLin = Submodule.span ℝ {v n} ∧
          Function.support (v n) = Function.support w ∧
          ∀ i : Fin 4,
            (0 < v n i ↔ 0 < w i) ∧ (v n i < 0 ↔ w i < 0) := by exact_reverting @Proofs.GC4.kernel_support_signs_persist.solution

end FixedPoints.GC4
