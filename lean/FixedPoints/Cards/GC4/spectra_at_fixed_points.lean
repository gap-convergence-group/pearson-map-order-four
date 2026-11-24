-- generated from card 01a1c6cd-9917-7e63-8c09-d39e258865f4
-- statement-hash: sha256v2:9fdbb04b89e0ee6a25b71750af3aa415f1e11099c00e5e5586e32681201be1f3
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
import FixedPoints.Proofs.GC4.spectra_at_fixed_points

namespace FixedPoints.GC4

theorem spectra_at_fixed_points :
    ∀ (N : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 6 → ℝ),
      IsOpen GC4.coordDomain ∧
      DifferentiableOn ℝ GC4.coordMap GC4.coordDomain ∧
      ((NaturalDomain N ∧ pearson N = N) → GC4.corrOfVec v = N →
        (N ∈ GC4.SignFixed →
          LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
            Polynomial.X ^ 6) ∧
        (N ∈ FPC.Orb FPC.Q →
          LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
            Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
              (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
              (Polynomial.X - Polynomial.C (3 / Real.sqrt 2))) ∧
        (N ∈ FPC.Orb (FPC.W FPC.cStar) →
          LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
            Polynomial.X ^ 3 *
              (Polynomial.X - Polynomial.C (Real.sqrt
                ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
                  (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)))) ^ 2 *
              (Polynomial.X - Polynomial.C
                (2 * FPC.cStar * (7 * FPC.cStar ^ 2 - 2 * FPC.cStar + 7) /
                  (14 * FPC.cStar - 1 - FPC.cStar ^ 2))) ∧
          0 < Real.sqrt ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
            (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)) ∧
          Real.sqrt ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
            (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)) < 1 ∧
          1 < 2 * FPC.cStar * (7 * FPC.cStar ^ 2 - 2 * FPC.cStar + 7) /
            (14 * FPC.cStar - 1 - FPC.cStar ^ 2)) ∧
        (N ∈ FPC.Orb FPC.V →
          LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
            Polynomial.X * (Polynomial.X - Polynomial.C (1 / Real.sqrt 3)) ^ 2 *
              (Polynomial.X - Polynomial.C (4 / Real.sqrt 3)) ^ 2 *
              (Polynomial.X - Polynomial.C 2)) ∧
        (N ∈ FPC.Orb FPC.U →
          LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
            Polynomial.X * (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
              (Polynomial.X - Polynomial.C (3 / 2)) ^ 2 *
              (Polynomial.X - Polynomial.C (3 / Real.sqrt 2)) ^ 2) ∧
        (N = FPC.T →
          LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
            Polynomial.X * (Polynomial.X - Polynomial.C (4 / 3)) ^ 3 *
              (Polynomial.X - Polynomial.C 2) ^ 2) ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → N ∈ FPC.Orb (GC4.curveC t) →
          LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
            Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C 1) *
              (Polynomial.X - Polynomial.C 1 - Polynomial.C (6 * t ^ 2)) *
              (Polynomial.X - Polynomial.C 2 + Polynomial.C (6 * t ^ 2)))) := by exact_reverting @Proofs.GC4.spectra_at_fixed_points.solution

end FixedPoints.GC4
