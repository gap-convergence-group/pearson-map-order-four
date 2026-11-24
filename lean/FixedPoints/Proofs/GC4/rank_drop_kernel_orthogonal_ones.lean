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
import FixedPoints.Cards.GC4.rank_transition
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.rank_drop_kernel_orthogonal_ones

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
  NaturalDomain R →
  R.rank = 3 →
  LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} →
  ones 4 ⬝ᵥ w = 0 →
  (pearson R).rank = 2 := by
  classical
  intro R w hR hrank hker hw
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hR.1.isHermitian
  have ho : WithLp.toLp 2 (ones 4) ∈ (LinearMap.ker R.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv' : v.ofLp ∈ LinearMap.ker R.mulVecLin := by
      have hz := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv)
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hz
    rw [hker, Submodule.mem_span_singleton] at hv'
    obtain ⟨a, ha⟩ := hv'
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, ← ha, dotProduct_smul, hw, smul_zero]
  have he : WithLp.toLp 2 (ones 4) ∈ LinearMap.range R.toEuclideanLin := by
    rwa [← hs.orthogonal_range, Submodule.orthogonal_orthogonal] at ho
  have hone : ones 4 ∈ range R := by
    obtain ⟨v, hv⟩ := he
    refine ⟨v.ofLp, ?_⟩
    have hz := congrArg WithLp.ofLp hv
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hz
  have ht := FixedPoints.GC4.rank_transition R hR
  rw [ite_eq_left hone, hrank] at ht
  omega

end FixedPoints.Proofs.GC4.rank_drop_kernel_orthogonal_ones
