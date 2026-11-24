-- generated from card 01a1c6cd-9919-75f5-97d2-da9938a09b4f
-- statement-hash: sha256v2:a659c15a22c79a4c8b781c0173916b64fc9b8ebe886dde9358f91f04b76dfc0d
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
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.GC4Coords
import LeanistCards
import FixedPoints.Proofs.GC4.retained_points_lipschitz_graph

namespace FixedPoints.GC4

theorem retained_points_lipschitz_graph :
    ∀ (E₁ : Type*) (E₂ : Type*)
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      (W : Set (E₁ × E₂)) (f : E₁ × E₂ → E₁ × E₂)
      (a b ε : ℝ),
      Bornology.IsBounded W →
      0 ≤ a → 0 < b → 0 ≤ ε →
      1 < b - 2 * ε → a + 2 * ε ≤ b - 2 * ε →
      (∀ x ∈ W, ∀ y ∈ W,
        b * ‖x.2 - y.2‖ - ε * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) ≤
          ‖(f x).2 - (f y).2‖ ∧
        ‖(f x).1 - (f y).1‖ ≤
          a * ‖x.1 - y.1‖ + ε * (‖x.1 - y.1‖ + ‖x.2 - y.2‖)) →
      ∀ p q : E₁ × E₂,
        p ∈ W → q ∈ W →
        (∀ k : ℕ, f^[k] p ∈ W) →
        (∀ k : ℕ, f^[k] q ∈ W) →
        ‖p.2 - q.2‖ ≤ ‖p.1 - q.1‖ := by exact_reverting @Proofs.GC4.retained_points_lipschitz_graph.solution

end FixedPoints.GC4
