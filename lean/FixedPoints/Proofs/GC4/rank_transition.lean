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
import FixedPoints.Cards.CFP.rank_bound_singular_fixed_points
open Matrix Classical
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.rank_transition

end FixedPoints.Proofs.GC4.rank_transition

-- Keep standard axiom names fully qualified in the final audit output.
set_option pp.fullNames true

namespace FixedPoints.Proofs.GC4.rank_transition

lemma centering_kernel :
    LinearMap.ker (H 4).mulVecLin = Submodule.span ℝ {ones 4} := by
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have he : x = (4 : ℝ)⁻¹ • (onesMat 4 *ᵥ x) := by
      simpa [H, sub_mulVec, smul_mulVec, sub_eq_zero] using hx
    refine ⟨(4 : ℝ)⁻¹ * ∑ j, x j, ?_⟩
    ext i
    have hi := congrFun he i
    simpa [ones, onesMat, mulVec, dotProduct] using hi.symm
  · rintro ⟨a, rfl⟩
    rw [H, sub_mulVec, smul_mulVec, one_mulVec]
    ext i
    norm_num [ones, onesMat, mulVec, dotProduct]
    ring

lemma rank_centering (R : Matrix (Fin 4) (Fin 4) ℝ) :
    (H 4 * R).rank +
      Module.finrank ℝ ↥(range R ⊓ LinearMap.ker (H 4).mulVecLin) = R.rank := by
  have hn := LinearMap.finrank_range_add_finrank_ker
    ((H 4).mulVecLin.domRestrict (range R))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq (range R)
      ((LinearMap.ker (H 4).mulVecLin).comap (range R).subtype),
    Submodule.map_comap_subtype] at hn
  unfold Matrix.rank
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact hn

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), NaturalDomain R →
  ((pearson R).rank : ℤ) = (R.rank : ℤ) -
    (if ones 4 ∈ range R then 1 else 0) := by
  intro R hR
  have hH : (H 4)ᵀ = H 4 := by
    ext i j
    simp [H, onesMat, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  have hr : (pearson R).rank = (H 4 * R).rank := by
    rw [(FixedPoints.CFP.rank_bound_singular_fixed_points 4 (by norm_num) R hR).1,
      ← Matrix.rank_transpose (R * H 4), Matrix.transpose_mul,
      hR.1.isHermitian.isSymm, hH]
  have hn := rank_centering R
  rw [centering_kernel] at hn
  by_cases h : ones 4 ∈ range R
  · rw [inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h),
      finrank_span_singleton (show ones 4 ≠ 0 by
        intro hz
        have := congrFun hz 0
        norm_num [ones] at this)] at hn
    rw [ite_eq_left h, hr]
    omega
  · rw [(Submodule.disjoint_span_singleton_of_notMem h).eq_bot,
      finrank_bot] at hn
    rw [ite_eq_right h, hr]
    omega

end FixedPoints.Proofs.GC4.rank_transition
