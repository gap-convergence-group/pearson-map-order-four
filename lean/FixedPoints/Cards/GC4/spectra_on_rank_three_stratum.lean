-- generated from card 01a1d0ea-664c-7998-add0-d9884bfcfbc6
-- statement-hash: sha256v2:6ff4dcccd4e0ba5521fa99113f4a89023d92c1b3a1f3e773919e4d284fdb78dd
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
import FixedPoints.Proofs.GC4.spectra_on_rank_three_stratum

open Matrix

namespace FixedPoints.GC4

theorem spectra_on_rank_three_stratum :
    ∀ (N : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 6 → ℝ),
      GC4.corrOfVec v = N →
      (N ∈ FPC.Orb FPC.V ∨ N ∈ FPC.Orb FPC.U ∨ N = FPC.T) →
        N.PosSemidef ∧ N.rank = 3 ∧ pearson N = N ∧
        (∀ z : Fin 6 → ℝ, fderiv ℝ (fun z : Fin 6 → ℝ => (GC4.corrOfVec z).det) v (fderiv ℝ GC4.coordMap v z) = 0) ∧
        ∀ h : ∀ z ∈ LinearMap.ker (fderiv ℝ (fun z : Fin 6 → ℝ => (GC4.corrOfVec z).det) v).toLinearMap,
            (fderiv ℝ GC4.coordMap v).toLinearMap z ∈ LinearMap.ker (fderiv ℝ (fun z : Fin 6 → ℝ => (GC4.corrOfVec z).det) v).toLinearMap,
          (N ∈ FPC.Orb FPC.V →
            LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
              (Polynomial.X - Polynomial.C (1 / Real.sqrt 3)) ^ 2 *
                (Polynomial.X - Polynomial.C (4 / Real.sqrt 3)) ^ 2 *
                (Polynomial.X - Polynomial.C 2)) ∧
          (N ∈ FPC.Orb FPC.U →
            LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
              (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
                (Polynomial.X - Polynomial.C (3 / 2)) ^ 2 *
                (Polynomial.X - Polynomial.C (3 / Real.sqrt 2)) ^ 2) ∧
          (N = FPC.T →
            LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
              (Polynomial.X - Polynomial.C (4 / 3)) ^ 3 *
                (Polynomial.X - Polynomial.C 2) ^ 2) := by exact_reverting @Proofs.GC4.spectra_on_rank_three_stratum.solution

end FixedPoints.GC4
