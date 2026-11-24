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
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.scalar_metric_gives_t

theorem solution :
    ∀ (X : Matrix (Fin 4) (Fin 3) ℝ)
  (R : Matrix (Fin 4) (Fin 4) ℝ)
  (M : Matrix (Fin 3) (Fin 3) ℝ),
  GC4.IsSimplexMetric X R M →
  (∃ c : ℝ, 0 < c ∧ M = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) →
  R = FPC.T := by
  intro X R M hmetric hscalar
  rcases hmetric with ⟨⟨hunit, hoff⟩, hpos, hR⟩
  rcases hscalar with ⟨c, hc, rfl⟩
  have hgram : X * (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * Xᵀ =
      c • (X * Xᵀ) := by
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hdiag : ∀ i, (X * (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * Xᵀ) i i = c := by
    intro i
    rw [hgram]
    change c * (∑ j, X i j * X i j) = c
    simp only [← pow_two, hunit i, mul_one]
  have hsqrt : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hcancel : (Real.sqrt c)⁻¹ * c * (Real.sqrt c)⁻¹ = 1 := by
    field_simp
    exact (Real.sq_sqrt hc.le).symm
  have hnorm : R = X * Xᵀ := by
    rw [hR]
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hdiag, hgram,
      Matrix.smul_apply, smul_eq_mul]
    calc
      (Real.sqrt c)⁻¹ * (c * (X * Xᵀ) i j) * (Real.sqrt c)⁻¹ =
          ((Real.sqrt c)⁻¹ * c * (Real.sqrt c)⁻¹) * (X * Xᵀ) i j := by ring
      _ = (X * Xᵀ) i j := by rw [hcancel, one_mul]
  rw [hnorm]
  ext i j
  by_cases hij : i = j
  · subst j
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, hunit i,
      FPC.T, onesMat]
  · norm_num [Matrix.mul_apply, Matrix.transpose_apply, hoff i j hij,
      FPC.T, onesMat, Matrix.one_apply, hij]

end FixedPoints.Proofs.GC4.scalar_metric_gives_t
