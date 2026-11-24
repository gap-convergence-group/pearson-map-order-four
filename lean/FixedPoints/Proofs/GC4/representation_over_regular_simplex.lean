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
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.representation_over_regular_simplex

lemma full_rank_injective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = n) : Function.Injective A.mulVec := by
  apply (LinearMap.ker_eq_bot (f := A.mulVecLin)).mp
  apply Submodule.finrank_eq_zero.mp
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = _ at h
  simpa [hA] using h

lemma simplex_gram (X : Matrix (Fin 4) (Fin 3) ℝ)
    (hX : IsRegularSimplexMatrix X) :
    X * Xᵀ = (4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      (1 / 3 : ℝ) • onesMat 4 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [mul_apply, pow_two, onesMat] using hX.1 i |>.trans (by norm_num : (1 : ℝ) = 4 / 3 - 1 / 3)
  · simpa [mul_apply, Matrix.one_apply, hij, onesMat, neg_div] using hX.2 i j hij

lemma simplex_rank (X : Matrix (Fin 4) (Fin 3) ℝ)
    (hX : IsRegularSimplexMatrix X) : X.rank = 3 := by
  rw [← rank_self_mul_transpose, simplex_gram X hX]
  exact (FixedPoints.FPC.tetrahedral_fixed_point (by norm_num)).2.2.2.1

lemma simplex_center (X : Matrix (Fin 4) (Fin 3) ℝ)
    (hX : IsRegularSimplexMatrix X) : Xᵀ *ᵥ ones 4 = 0 := by
  apply full_rank_injective X (simplex_rank X hX)
  rw [mulVec_zero, mulVec_mulVec, simplex_gram X hX]
  simp only [sub_mulVec, smul_mulVec, one_mulVec]
  ext i
  norm_num [onesMat, ones, mulVec, dotProduct]

lemma simplex_constant (X : Matrix (Fin 4) (Fin 3) ℝ)
    (hX : IsRegularSimplexMatrix X) (v : Fin 4 → ℝ)
    (hv : Xᵀ *ᵥ v = 0) : ∀ i, v i = v 0 := by
  have h : (X * Xᵀ) *ᵥ v = 0 := by rw [← mulVec_mulVec, hv, mulVec_zero]
  rw [simplex_gram X hX] at h
  have hi (i : Fin 4) := congrFun h i
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at hi
  have hone (i : Fin 4) : (onesMat 4 *ᵥ v) i = ∑ j, v j := by
    simp [onesMat, mulVec, dotProduct]
  intro i
  have h1 := hi i
  have h0 := hi 0
  rw [hone i] at h1
  rw [hone 0] at h0
  linarith

lemma positive_support (w : Fin 4 → ℝ) (hw : HasPositiveSupport w 4) :
    ∀ i, 0 < w i := by
  have h : {i | 0 < w i} = (Set.univ : Set (Fin 4)) :=
    (Set.eq_univ_iff_ncard _).mpr (by simpa using hw.2)
  intro i
  have : i ∈ {i | 0 < w i} := by rw [h]; trivial
  exact this


lemma simplex_projection (X : Matrix (Fin 4) (Fin 3) ℝ)
    (hX : IsRegularSimplexMatrix X) :
    X * ((3 / 4 : ℝ) • Xᵀ) = H 4 := by
  rw [Matrix.mul_smul, simplex_gram X hX]
  ext i j
  simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num
  ring

lemma simplex_H (X : Matrix (Fin 4) (Fin 3) ℝ)
    (hX : IsRegularSimplexMatrix X) : H 4 * X = X := by
  have hs (j : Fin 3) : ∑ i, X i j = 0 := by
    have h := congrFun (simplex_center X hX) j
    simpa [mulVec, dotProduct, ones] using h
  have hz : onesMat 4 * X = 0 := by
    ext i j
    simpa [mul_apply, onesMat] using hs j
  simp [H, Matrix.sub_mul, Matrix.smul_mul, hz]

lemma simplex_left_inverse (X : Matrix (Fin 4) (Fin 3) ℝ)
    (hX : IsRegularSimplexMatrix X) :
    ((3 / 4 : ℝ) • Xᵀ) * X = 1 := by
  have h : X * (((3 / 4 : ℝ) • Xᵀ) * X) = X * (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← Matrix.mul_assoc, simplex_projection X hX, simplex_H X hX, Matrix.mul_one]
  ext i j
  have hc := congrArg (fun A : Matrix (Fin 4) (Fin 3) ℝ => A.col j) h
  simp only [col_mul_eq_mulVec_col] at hc
  exact congrFun (full_rank_injective X (simplex_rank X hX) hc) i

lemma centered_H (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hB : Bᵀ = B) (hb : B *ᵥ ones 4 = 0) :
    H 4 * B = B ∧ B * H 4 = B := by
  have hz : B * onesMat 4 = 0 := by
    ext i j
    simpa [mul_apply, mulVec, dotProduct, onesMat, ones] using congrFun hb i
  have hr : B * H 4 = B := by simp [H, mul_sub, hz]
  refine ⟨?_, hr⟩
  have ht := congrArg Matrix.transpose hr
  have hh : (H 4)ᵀ = H 4 := by
    ext i j
    simp [H, Matrix.one_apply, onesMat, eq_comm]
  simpa only [transpose_mul, hh, hB] using ht


lemma metric_exists (X : Matrix (Fin 4) (Fin 3) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : IsRegularSimplexMatrix X) (hR : R ∈ CFP.CorrelationMatrices 4)
    (hr : R.rank = 3) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (hker : R *ᵥ w = 0) : ∃ M, IsSimplexMetric X R M := by
  let B := diagonal w * R * diagonal w
  let L := (3 / 4 : ℝ) • Xᵀ
  let M := L * B * Lᵀ
  have hB : B.PosSemidef := by
    simpa [B] using hR.1.mul_mul_conjTranspose_same (diagonal w)
  have hM : M.PosSemidef := by
    simpa [M] using hB.mul_mul_conjTranspose_same L
  have hb : B *ᵥ ones 4 = 0 := by
    have hd : diagonal w *ᵥ ones 4 = w := by ext i; simp [mulVec_diagonal, ones]
    simp only [B, ← mulVec_mulVec, hd, hker, mulVec_zero]
  have hsym : Bᵀ = B := by simpa using hB.isHermitian.eq
  have hH : (H 4)ᵀ = H 4 := by
    ext i j
    simp [H, Matrix.one_apply, onesMat, eq_comm]
  have hgram : X * M * Xᵀ = B := by
    calc
      X * M * Xᵀ = (X * L) * B * (X * L)ᵀ := by
        simp only [M, transpose_mul, Matrix.mul_assoc]
      _ = H 4 * B * H 4 := by rw [simplex_projection X hX, hH]
      _ = B := by rw [(centered_H B hsym hb).1, (centered_H B hsym hb).2]
  have hdiag (i : Fin 4) : Real.sqrt ((X * M * Xᵀ) i i) = w i := by
    rw [hgram]
    have he : B i i = w i ^ 2 := by simp [B, mul_diagonal, diagonal_mul, hR.2 i, pow_two]
    rw [he, Real.sqrt_sq (hw i).le]
  have hrep : R = diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) *
      (X * M * Xᵀ) * diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) := by
    simp only [hdiag]
    rw [hgram]
    ext i j
    simp only [B, mul_diagonal, diagonal_mul]
    field_simp [(hw i).ne', (hw j).ne']
  have hmrank : M.rank = 3 := by
    apply le_antisymm (by simpa using M.rank_le_card_width)
    calc
      3 = R.rank := hr.symm
      _ ≤ (X * M * Xᵀ).rank := by
        conv_lhs => rw [hrep]
        exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      _ ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact ⟨M, hX, hM.posDef_iff_mulVec_injective.mpr (full_rank_injective M hmrank), hrep⟩


lemma metric_diag_pos (X : Matrix (Fin 4) (Fin 3) ℝ)
    (hX : IsRegularSimplexMatrix X) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.PosDef) (i : Fin 4) : 0 < Real.sqrt ((X * M * Xᵀ) i i) := by
  have hx : X i ≠ 0 := by
    intro hz
    have h := hX.1 i
    simp [hz] at h
  have he : (X * M * Xᵀ) i i = X i ⬝ᵥ M *ᵥ X i := by
    rw [dotProduct_mulVec]
    rfl
  rw [Real.sqrt_pos, he]
  simpa using hM.dotProduct_mulVec_pos hx

lemma diagonal_injective (d : Fin 4 → ℝ) (hd : ∀ i, d i ≠ 0) :
    Function.Injective (diagonal d).mulVec := by
  intro a b hab
  ext i
  have h := congrFun hab i
  simp only [mulVec_diagonal] at h
  exact mul_left_cancel₀ (hd i) h

lemma metric_kernel (X : Matrix (Fin 4) (Fin 3) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsSimplexMetric X R M) (v : Fin 4 → ℝ) (hv : R *ᵥ v = 0) :
    ∃ t : ℝ, ∀ i, v i = t * Real.sqrt ((X * M * Xᵀ) i i) := by
  let d : Fin 4 → ℝ := fun i => Real.sqrt ((X * M * Xᵀ) i i)
  let D := diagonal (fun i => (d i)⁻¹)
  have hd (i : Fin 4) : 0 < d i := metric_diag_pos X hM.1 M hM.2.1 i
  have hiD : Function.Injective D.mulVec :=
    diagonal_injective _ (fun i => inv_ne_zero (hd i).ne')
  have hrep : R = D * (X * M * Xᵀ) * D := hM.2.2
  have hzero : (X * M * Xᵀ) *ᵥ (D *ᵥ v) = 0 := by
    apply hiD
    simpa only [hrep, ← mulVec_mulVec, mulVec_zero] using hv
  have hx : Xᵀ *ᵥ (D *ᵥ v) = 0 := by
    apply hM.2.1.mulVec_injective
    apply full_rank_injective X (simplex_rank X hM.1)
    simpa only [← mulVec_mulVec, mulVec_zero] using hzero
  have hc := simplex_constant X hM.1 (D *ᵥ v) hx
  refine ⟨(D *ᵥ v) 0, ?_⟩
  intro i
  have he := hc i
  change v i = (D *ᵥ v) 0 * d i
  change (diagonal (fun j => (d j)⁻¹) *ᵥ v) i = (D *ᵥ v) 0 at he
  rw [mulVec_diagonal] at he
  calc
    v i = d i * ((d i)⁻¹ * v i) := by rw [← mul_assoc, mul_inv_cancel₀ (hd i).ne', one_mul]
    _ = (D *ᵥ v) 0 * d i := by rw [he, mul_comm]

lemma metric_norm_kernel (X : Matrix (Fin 4) (Fin 3) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsSimplexMetric X R M) :
    R *ᵥ (fun i => Real.sqrt ((X * M * Xᵀ) i i)) = 0 := by
  have hd : diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) *ᵥ
      (fun i => Real.sqrt ((X * M * Xᵀ) i i)) = ones 4 := by
    ext i
    simp [mulVec_diagonal, ones, (metric_diag_pos X hM.1 M hM.2.1 i).ne']
  rw [hM.2.2]
  simp only [← mulVec_mulVec, hd, simplex_center X hM.1, mulVec_zero]

lemma metric_unnormalize (X : Matrix (Fin 4) (Fin 3) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsSimplexMetric X R M) (i j : Fin 4) :
    (X * M * Xᵀ) i j = Real.sqrt ((X * M * Xᵀ) i i) * R i j *
      Real.sqrt ((X * M * Xᵀ) j j) := by
  have hi := (metric_diag_pos X hM.1 M hM.2.1 i).ne'
  have hj := (metric_diag_pos X hM.1 M hM.2.1 j).ne'
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) hM.2.2
  simp only [mul_diagonal, diagonal_mul] at he
  rw [he]
  field_simp

theorem solution :
    ∀ (X : Matrix (Fin 4) (Fin 3) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsRegularSimplexMatrix X →
  R ∈ CFP.CorrelationMatrices 4 →
  R.rank = 3 →
  (∃ w : Fin 4 → ℝ, GC4.HasPositiveSupport w 4 ∧ R *ᵥ w = 0) →
  ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
    GC4.IsSimplexMetric X R M ∧
    ∀ N : Matrix (Fin 3) (Fin 3) ℝ,
      GC4.IsSimplexMetric X R N →
      ∃ c : ℝ, 0 < c ∧ N = c • M := by
  intro X R hX hR hr ⟨w, hw, hker⟩
  obtain ⟨M, hM⟩ := metric_exists X R hX hR hr w (positive_support w hw) hker
  refine ⟨M, hM, ?_⟩
  intro N hN
  obtain ⟨t, ht⟩ := metric_kernel X R M hM
    (fun i => Real.sqrt ((X * N * Xᵀ) i i)) (metric_norm_kernel X R N hN)
  have htpos : 0 < t := by
    have hp : 0 < t * Real.sqrt ((X * M * Xᵀ) 0 0) := by
      rw [← ht 0]
      exact metric_diag_pos X hX N hN.2.1 0
    exact (mul_pos_iff_of_pos_right (metric_diag_pos X hX M hM.2.1 0)).mp hp
  have hg : X * N * Xᵀ = t ^ 2 • (X * M * Xᵀ) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, metric_unnormalize X R N hN i j,
      metric_unnormalize X R M hM i j, ht i, ht j]
    ring
  let L := (3 / 4 : ℝ) • Xᵀ
  have hl : L * X = 1 := simplex_left_inverse X hX
  have hlt : Xᵀ * Lᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose hl
  have he (P : Matrix (Fin 3) (Fin 3) ℝ) : L * (X * P * Xᵀ) * Lᵀ = P := by
    calc
      L * (X * P * Xᵀ) * Lᵀ = (L * X) * P * (Xᵀ * Lᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = P := by rw [hl, hlt, Matrix.one_mul, Matrix.mul_one]
  refine ⟨t ^ 2, sq_pos_of_pos htpos, ?_⟩
  calc
    N = L * (X * N * Xᵀ) * Lᵀ := (he N).symm
    _ = t ^ 2 • (L * (X * M * Xᵀ) * Lᵀ) := by
      rw [hg, Matrix.mul_smul, Matrix.smul_mul]
    _ = t ^ 2 • M := by rw [he M]

end FixedPoints.Proofs.GC4.representation_over_regular_simplex
