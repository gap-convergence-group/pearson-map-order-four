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
import FixedPoints.Cards.GC4.representation_over_regular_simplex
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.update_simplex_metric

open FixedPoints.Proofs.GC4.representation_over_regular_simplex

lemma h4_symm : (H 4)ᵀ = H 4 := by
  ext i j
  simp [H, Matrix.one_apply, onesMat, eq_comm]

lemma h4_sq : H 4 * H 4 = H 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

lemma weighted_scatter (X : Matrix (Fin 4) (Fin 3) ℝ)
    (hX : IsRegularSimplexMatrix X) (d : Fin 4 → ℝ) (hd : ∀ i, 0 < d i) :
    (gramScatter (diagonal (fun i => (d i)⁻¹) * X)).PosDef := by
  let A := diagonal (fun i => (d i)⁻¹) * X
  have hker (v : Fin 3 → ℝ) (hv : (H 4 * A) *ᵥ v = 0) : v = 0 := by
    let c := (4 : ℝ)⁻¹ * ∑ i, (A *ᵥ v) i
    have hconst (i : Fin 4) : (A *ᵥ v) i = c := by
      have hz : H 4 *ᵥ (A *ᵥ v) = 0 := by rwa [mulVec_mulVec]
      have hi := congrFun hz i
      simp only [H, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simpa [onesMat, mulVec, dotProduct, c] using sub_eq_zero.mp hi
    have he (i : Fin 4) : (X *ᵥ v) i = c * d i := by
      have hi := hconst i
      change ((diagonal (fun i => (d i)⁻¹) * X) *ᵥ v) i = c at hi
      rw [← mulVec_mulVec, mulVec_diagonal] at hi
      calc
        (X *ᵥ v) i = d i * ((d i)⁻¹ * (X *ᵥ v) i) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hd i).ne', one_mul]
        _ = c * d i := by rw [hi, mul_comm]
    have hs : ∑ i, (X *ᵥ v) i = 0 := by
      have hz : ones 4 ᵥ* X = 0 := by
        simpa only [Matrix.mulVec_transpose] using simplex_center X hX
      have hh : ones 4 ⬝ᵥ (X *ᵥ v) = 0 := by rw [dotProduct_mulVec, hz, zero_dotProduct]
      simpa [dotProduct, ones] using hh
    have hc : c = 0 := by
      simp_rw [he] at hs
      rw [← Finset.mul_sum] at hs
      exact (mul_eq_zero.mp hs).resolve_right (ne_of_gt (Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty))
    apply full_rank_injective X (simplex_rank X hX)
    ext i
    simp [he, hc]
  have hinj : Function.Injective (H 4 * A).mulVec := by
    intro v w h
    have hz : (H 4 * A) *ᵥ (v - w) = 0 := by rw [mulVec_sub, h, sub_self]
    exact sub_eq_zero.mp (hker _ hz)
  have hp := Matrix.PosDef.conjTranspose_mul_self (H 4 * A) hinj
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_mul, h4_symm,
    Matrix.mul_assoc, ← Matrix.mul_assoc (H 4) (H 4), h4_sq, gramScatter, A] using hp

lemma inv_sqrt_scale (a b : ℝ) (ha : 0 < a) :
    (Real.sqrt (a⁻¹ * b * a⁻¹))⁻¹ * a⁻¹ = (Real.sqrt b)⁻¹ := by
  rw [show a⁻¹ * b * a⁻¹ = a⁻¹ ^ 2 * b by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (inv_pos.mpr ha)),
    _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]

theorem solution :
    ∀ (X : Matrix (Fin 4) (Fin 3) ℝ)
  (R : Matrix (Fin 4) (Fin 4) ℝ)
  (M : Matrix (Fin 3) (Fin 3) ℝ),
  GC4.IsSimplexMetric X R M →
    (GC4.gramScatter
      (diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) * X)).PosDef ∧
    ∃ M' : Matrix (Fin 3) (Fin 3) ℝ,
      M' = M * GC4.gramScatter
        (diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) * X) * M ∧
      GC4.IsSimplexMetric X (pearson R) M' := by
  intro X R M h
  rcases h with ⟨hX, hM, hR⟩
  let d : Fin 4 → ℝ := fun i => Real.sqrt ((X * M * Xᵀ) i i)
  have hd : ∀ i, 0 < d i := metric_diag_pos X hX M hM
  let A := diagonal (fun i => (d i)⁻¹) * X
  have hC : (gramScatter A).PosDef := weighted_scatter X hX d hd
  let N := M * gramScatter A * M
  have hN : N.PosDef := by
    have hh := hC.conjTranspose_mul_mul_same hM.mulVec_injective
    simpa only [hM.isHermitian.eq] using hh
  refine ⟨hC, N, rfl, hX, hN, ?_⟩
  let B := X * N * Xᵀ
  have ht : R * H 4 * R = diagonal (fun i => (d i)⁻¹) * B *
      diagonal (fun i => (d i)⁻¹) := by
    rw [hR]
    simp only [B, N, gramScatter, A, d, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  have hs (i : Fin 4) : (rowLen R i)⁻¹ * (d i)⁻¹ = (Real.sqrt (B i i))⁻¹ := by
    change (Real.sqrt ((R * H 4 * R) i i))⁻¹ * (d i)⁻¹ = _
    rw [ht]
    simp only [diagonal_mul, mul_diagonal]
    exact inv_sqrt_scale (d i) (B i i) (hd i)
  change pearson R = diagonal (fun i => (Real.sqrt (B i i))⁻¹) * B *
    diagonal (fun i => (Real.sqrt (B i i))⁻¹)
  rw [pearson, ht]
  ext i j
  simp only [diagonal_mul, mul_diagonal]
  calc
    (rowLen R i)⁻¹ * ((d i)⁻¹ * B i j * (d j)⁻¹) * (rowLen R j)⁻¹ =
        ((rowLen R i)⁻¹ * (d i)⁻¹) * B i j *
          ((rowLen R j)⁻¹ * (d j)⁻¹) := by ring
    _ = _ := by rw [hs i, hs j]

end FixedPoints.Proofs.GC4.update_simplex_metric
