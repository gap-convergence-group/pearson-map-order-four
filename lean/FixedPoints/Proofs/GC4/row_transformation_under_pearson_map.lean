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
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
open Matrix
open scoped MatrixOrder
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.row_transformation_under_pearson_map

lemma centering_four_posSemidef : (H 4).PosSemidef := by
  have h : (H 4)ᵀ * H 4 = H 4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply]
  simpa only [conjTranspose_eq_transpose_of_trivial, h] using
    Matrix.posSemidef_conjTranspose_mul_self (H 4)

theorem solution :
    ∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin n) ℝ),
  NaturalDomain R →
  GC4.AreGramVectors R Y →
  GC4.AreGramVectors (pearson R)
    (GC4.rownorm (Y * CFC.sqrt (GC4.gramScatter Y))) := by
  intro n R Y hR hY
  have hS : (GC4.gramScatter Y).PosSemidef := by
    simpa only [GC4.gramScatter, conjTranspose_eq_transpose_of_trivial] using
      centering_four_posSemidef.conjTranspose_mul_mul_same Y
  have hsqrt_sym : (CFC.sqrt (GC4.gramScatter Y))ᵀ =
      CFC.sqrt (GC4.gramScatter Y) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg (GC4.gramScatter Y)).posSemidef.isHermitian.eq
  have hsqrt_mul := CFC.sqrt_mul_sqrt_self (GC4.gramScatter Y) hS.nonneg
  let A := Y * CFC.sqrt (GC4.gramScatter Y)
  have hGram : A * Aᵀ = R * H 4 * R := by
    calc
      A * Aᵀ = Y * (CFC.sqrt (GC4.gramScatter Y) *
          CFC.sqrt (GC4.gramScatter Y)) * Yᵀ := by
        simp only [A, Matrix.transpose_mul, hsqrt_sym, Matrix.mul_assoc]
      _ = R * H 4 * R := by
        rw [hsqrt_mul, hY.1]
        simp only [GC4.gramScatter, Matrix.mul_assoc]
  have hLength (i : Fin 4) : (∑ k, A i k ^ 2) = rowLenSq R i := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two, rowLenSq] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i) hGram
  have hNorm : GC4.rownorm A = diagonal (fun i => (rowLen R i)⁻¹) * A := by
    ext i j
    simp only [GC4.rownorm, Matrix.of_apply, Matrix.diagonal_mul, hLength,
      rowLen, div_eq_mul_inv, mul_comm]
  have hUpdated : pearson R = GC4.rownorm A * (GC4.rownorm A)ᵀ := by
    rw [hNorm, Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [pearson, ← hGram]
    simp only [Matrix.mul_assoc]
  refine ⟨hUpdated, ?_⟩
  intro i
  have hDiag := ((FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1
    R hR).2.1 i
  rw [hUpdated] at hDiag
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hDiag

end FixedPoints.Proofs.GC4.row_transformation_under_pearson_map
