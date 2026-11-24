-- generated from card 01a1d197-909c-7513-9fbe-0053d51eff2c
-- statement-hash: sha256v2:c9657bb0f2a1f99cb181dde0dfe37a65f3658732e757ed42e14ded002ddd07d1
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
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Coords
import LeanistCards
import FixedPoints.Proofs.GC4.spectra_on_rank_two_stratum

open Matrix

namespace FixedPoints.GC4

theorem spectra_on_rank_two_stratum :
    ∀ (N : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 6 → ℝ),
    GC4.corrOfVec v = N →
    (N ∈ FPC.Orb FPC.Q ∨ N ∈ FPC.Orb (FPC.W FPC.cStar) ∨
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 3 ∧ N ∈ FPC.Orb (GC4.curveC t)) →
      N.PosSemidef ∧ N.rank = 2 ∧ pearson N = N ∧
      ∃ K : Submodule ℝ (Fin 6 → ℝ),
        (∀ z : Fin 6 → ℝ, z ∈ K ↔
          ∀ x y : Fin 4 → ℝ, N *ᵥ x = 0 → N *ᵥ y = 0 →
            x ⬝ᵥ ((GC4.corrOfVec z - 1) *ᵥ y) = 0) ∧
        Module.finrank ℝ K = 3 ∧
        (∀ z : Fin 6 → ℝ, fderiv ℝ GC4.coordMap v z ∈ K) ∧
        ∀ h : ∀ z ∈ K, (fderiv ℝ GC4.coordMap v).toLinearMap z ∈ K,
          (N ∈ FPC.Orb FPC.Q →
            LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
              (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
                (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
                (Polynomial.X - Polynomial.C (3 / Real.sqrt 2))) ∧
          (N ∈ FPC.Orb (FPC.W FPC.cStar) →
            LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
              (Polynomial.X - Polynomial.C (Real.sqrt
                ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
                  (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)))) ^ 2 *
                (Polynomial.X - Polynomial.C
                  (2 * FPC.cStar * (7 * FPC.cStar ^ 2 - 2 * FPC.cStar + 7) /
                    (14 * FPC.cStar - 1 - FPC.cStar ^ 2))) ∧
            Real.sqrt ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
              (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)) < 1 ∧
            1 < 2 * FPC.cStar * (7 * FPC.cStar ^ 2 - 2 * FPC.cStar + 7) /
              (14 * FPC.cStar - 1 - FPC.cStar ^ 2)) ∧
          (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → N ∈ FPC.Orb (GC4.curveC t) →
            LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
              (Polynomial.X - Polynomial.C 1) *
                (Polynomial.X - Polynomial.C 1 - Polynomial.C (6 * t ^ 2)) *
                (Polynomial.X - Polynomial.C 2 + Polynomial.C (6 * t ^ 2))) ∧
          ∃ r : ℝ, 1 < r ∧
            (LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h)).IsRoot r := by exact_reverting @Proofs.GC4.spectra_on_rank_two_stratum.solution

end FixedPoints.GC4
