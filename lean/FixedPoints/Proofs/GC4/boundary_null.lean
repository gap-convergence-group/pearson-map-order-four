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
import FixedPoints.Helpers.N4.RankStart
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.boundary_null

/-- A correlation matrix (positive semidefinite, unit diagonal) that is not positive definite
has determinant zero: a positive semidefinite matrix with nonzero determinant is positive
definite. -/
lemma det_eq_zero_of_correlation_not_posDef {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ CFP.CorrelationMatrices p) (hnot : ¬ R.PosDef) : R.det = 0 := by
  by_contra hdet
  exact hnot (hR.1.posDef_iff_det_ne_zero.mpr hdet)

/-- The boundary set (correlation matrices that are not positive definite, in the six
coordinates) is contained in the zero set of the determinant. -/
lemma boundary_subset_singular :
    {v : Fin 6 → ℝ | GC4.corrOfVec v ∈ CFP.CorrelationMatrices 4 ∧ ¬ (GC4.corrOfVec v).PosDef} ⊆
      {v : Fin 6 → ℝ | (GC4.corrOfVec v).det = 0} :=
  fun _ hv => det_eq_zero_of_correlation_not_posDef hv.1 hv.2

theorem solution :
    ∀ (_ : Unit),
  MeasureTheory.volume
    {v : Fin 6 → ℝ | GC4.corrOfVec v ∈ CFP.CorrelationMatrices 4 ∧ ¬ (GC4.corrOfVec v).PosDef} = 0 := by
  intro _
  -- The zero set of the determinant is Lebesgue null, and it contains the boundary set.
  exact MeasureTheory.measure_mono_null boundary_subset_singular
    FixedPoints.Helpers.N4RankStart.singular_start_null

end FixedPoints.Proofs.GC4.boundary_null
