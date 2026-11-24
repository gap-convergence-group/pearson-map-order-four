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
import FixedPoints.Cards.GC4.rank_transition
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.kernel_transport

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
  NaturalDomain R →
  R.rank = 3 →
  LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} →
  (ones 4 ⬝ᵥ w) ≠ 0 →
  LinearMap.ker (pearson R).mulVecLin = Submodule.span ℝ {D R *ᵥ w} := by
  intro R w hR hrank hker hsum
  have hw : R *ᵥ w = 0 := by
    have hwmem : w ∈ LinearMap.ker R.mulVecLin := by
      rw [hker]
      exact Submodule.subset_span (Set.mem_singleton w)
    exact hwmem
  have hsym : Rᵀ = R := hR.1.isHermitian.isSymm
  have hones : ones 4 ∉ range R := by
    rintro ⟨x, hx⟩
    change R *ᵥ x = ones 4 at hx
    apply hsum
    rw [← hx, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hsym, hw, zero_dotProduct]
  have hprank : (pearson R).rank = 3 := by
    have ht := FixedPoints.GC4.rank_transition R hR
    simp only [hones, if_false, sub_zero, hrank] at ht
    exact_mod_cast ht
  have hd : ∀ i, rowLen R i ≠ 0 := fun i =>
    ne_of_gt (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR i)
  have hwinv : diagonal (fun i => (rowLen R i)⁻¹) *ᵥ (D R *ᵥ w) = w := by
    ext i
    simp [D, Matrix.mulVec_diagonal, ← mul_assoc, hd i]
  have hwne : w ≠ 0 := by
    intro hz
    apply hsum
    simp [hz]
  have hDwne : D R *ᵥ w ≠ 0 := by
    intro hz
    apply hwne
    rw [hz, Matrix.mulVec_zero] at hwinv
    exact hwinv.symm
  have hDwker : D R *ᵥ w ∈ LinearMap.ker (pearson R).mulVecLin := by
    change pearson R *ᵥ (D R *ᵥ w) = 0
    simp only [pearson, ← Matrix.mulVec_mulVec, hwinv, hw, Matrix.mulVec_zero]
  have hdim : Module.finrank ℝ (LinearMap.ker (pearson R).mulVecLin) = 1 := by
    have ht := LinearMap.finrank_range_add_finrank_ker (pearson R).mulVecLin
    change (pearson R).rank + Module.finrank ℝ (LinearMap.ker (pearson R).mulVecLin) =
      Module.finrank ℝ (Fin 4 → ℝ) at ht
    simp only [hprank, Module.finrank_pi, Module.finrank_self, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at ht
    omega
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hDwker)
  · rw [finrank_span_singleton hDwne, hdim]

end FixedPoints.Proofs.GC4.kernel_transport
