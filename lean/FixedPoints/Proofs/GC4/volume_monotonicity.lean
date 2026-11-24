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
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.FPC.zero_exact_residuals_rational_representatives
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.volume_monotonicity

lemma minor_normalization (M : Matrix (Fin 4) (Fin 4) ℝ)
    (d : Fin 4 → ℝ) (e : Fin 3 → Fin 4) :
    ((diagonal d * M * diagonal d).submatrix e e).det =
      (∏ i, d (e i)) ^ 2 * (M.submatrix e e).det := by
  have h : (diagonal d * M * diagonal d).submatrix e e =
      diagonal (d ∘ e) * M.submatrix e e * diagonal (d ∘ e) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_def]
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  simp only [Function.comp_def]
  ring

lemma second_gap_ordered (x y z : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    let t := x + y + z
    let p := x * y + x * z + y * z
    let r := x * y * z
    0 ≤ 8 * t * p ^ 2 - 9 * (3 * t ^ 2 - p) * r := by
  dsimp
  set b := y - x with hb
  set c := z - y with hc
  have hb0 : 0 ≤ b := sub_nonneg.mpr hxy
  have hc0 : 0 ≤ c := sub_nonneg.mpr hyz
  have hy : y = x + b := by linarith
  have hz : z = x + b + c := by linarith
  rw [hy, hz]
  ring_nf
  positivity
set_option maxHeartbeats 2000000 in
lemma first_gap_ordered (x y z : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    let t := x + y + z
    let p := x * y + x * z + y * z
    let r := x * y * z
    let L := p ^ 2 - t * r
    0 ≤ 8 * t ^ 3 * (L ^ 3 - 2 * t * r * L ^ 2 + 4 * p * r ^ 2 * L - 8 * r ^ 4) -
      p ^ 3 * (t * p - r) ^ 3 := by
  dsimp
  set b := y - x with hb
  set c := z - y with hc
  have hb0 : 0 ≤ b := sub_nonneg.mpr hxy
  have hc0 : 0 ≤ c := sub_nonneg.mpr hyz
  have hy : y = x + b := by linarith
  have hz : z = x + b + c := by linarith
  rw [hy, hz]
  ring_nf
  positivity
lemma plane_polynomial_bounds (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let t := x + y + z
    let p := x * y + x * z + y * z
    let r := x * y * z
    let L := p ^ 2 - t * r
    (0 ≤ 8 * t ^ 3 * (L ^ 3 - 2 * t * r * L ^ 2 + 4 * p * r ^ 2 * L - 8 * r ^ 4) -
      p ^ 3 * (t * p - r) ^ 3) ∧ (0 ≤ 8 * t * p ^ 2 - 9 * (3 * t ^ 2 - p) * r) := by
  have sorted (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :=
    And.intro (first_gap_ordered a b c ha hab hbc) (second_gap_ordered a b c ha hab hbc)
  dsimp only at *
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact sorted x y z hx hxy hyz
    · rcases le_total x z with hxz | hzx
      · convert sorted x z y hx hxz hzy using 2 <;> ring
      · convert sorted z x y hz hzx hxy using 2 <;> ring
  · rcases le_total x z with hxz | hzx
    · convert sorted y x z hy hyx hxz using 2 <;> ring
    · rcases le_total y z with hyz | hzy
      · convert sorted y z x hy hyz hzx using 2 <;> ring
      · convert sorted z y x hz hzy hyx using 2 <;> ring


lemma principal_posDef {n : ℕ} (R : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hR : R.PosSemidef) (w : Fin (n+1) → ℝ)
    (hker : LinearMap.ker R.mulVecLin = Submodule.span ℝ {w})
    (i : Fin (n+1)) (hwi : w i ≠ 0) :
    (R.submatrix i.succAbove i.succAbove).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(hR.submatrix i.succAbove).isHermitian, ?_⟩
  intro x hx
  apply lt_of_le_of_ne' ((hR.submatrix i.succAbove).dotProduct_mulVec_nonneg x)
  intro hzero
  let y : Fin (n+1) → ℝ := i.insertNth 0 x
  have he : star y ⬝ᵥ R *ᵥ y =
      star x ⬝ᵥ (R.submatrix i.succAbove i.succAbove) *ᵥ x := by
    simp only [dotProduct, mulVec, star_trivial]
    rw [Fin.sum_univ_succAbove _ i]
    simp only [y, Fin.insertNth_apply_same, zero_mul, zero_add,
      Fin.insertNth_apply_succAbove, Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_succAbove _ i]
    simp
  have hyker : R *ᵥ y = 0 := hR.dotProduct_mulVec_zero_iff.mp (he.trans hzero)
  have hyspan : y ∈ Submodule.span ℝ {w} := by
    rw [← hker]
    exact hyker
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hyspan
  have ha0 : a = 0 := by
    have h := congrFun ha i
    simp only [Pi.smul_apply, smul_eq_mul, y, Fin.insertNth_apply_same] at h
    exact (mul_eq_zero.mp h).resolve_right hwi
  have hy0 : y = 0 := by rw [← ha, ha0, zero_smul]
  apply hx
  ext j
  have h := congrFun hy0 (i.succAbove j)
  simpa only [y, Fin.insertNth_apply_succAbove, Pi.zero_apply] using h
lemma support_positive (w : Fin 4 → ℝ) (hw : HasPositiveSupport w 3)
    (hw3 : w 3 = 0) : ∀ i : Fin 3, 0 < w i.castSucc := by
  have hc : ({i : Fin 4 | 0 < w i}ᶜ).ncard ≤ 1 := by
    rw [Set.ncard_compl, hw.2]
    norm_num
  have hsub := Set.ncard_le_one_iff_subsingleton.mp hc
  intro i
  by_contra hi
  have h3 : (3 : Fin 4) ∈ {i : Fin 4 | 0 < w i}ᶜ := by simp [hw3]
  have h := hsub hi h3
  have hval := congrArg Fin.val h
  have hlt := i.isLt
  simp only [Fin.val_castSucc] at hval
  norm_num at hval
  omega

lemma volume_positive (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.PosSemidef)
    (w : Fin 4 → ℝ)
    (hker : LinearMap.ker R.mulVecLin = Submodule.span ℝ {w})
    (hw : HasPositiveSupport w 3) (hw3 : w 3 = 0) :
    0 < supportThreeVolume R := by
  apply Real.rpow_pos_of_pos
  apply Finset.prod_pos
  intro i _
  exact (principal_posDef R hR w hker i.castSucc (ne_of_gt (support_positive w hw hw3 i))).det_pos

lemma second_gap_sos (x y z : ℝ) :
    let t := x + y + z
    let p := x * y + x * z + y * z
    let r := x * y * z
    8 * t * p ^ 2 - 9 * (3 * t ^ 2 - p) * r =
      (x - y) ^ 2 * (5 / 2 * x * y * z + 8 * z ^ 3) +
      (y - z) ^ 2 * (5 / 2 * x * y * z + 8 * x ^ 3) +
      (z - x) ^ 2 * (5 / 2 * x * y * z + 8 * y ^ 3) := by
  dsimp
  ring

lemma second_gap_eq_zero (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 8 * (x+y+z) * (x*y+x*z+y*z) ^ 2 -
      9 * (3 * (x+y+z) ^ 2 - (x*y+x*z+y*z)) * (x*y*z) = 0) :
    x = y ∧ y = z := by
  rw [second_gap_sos] at h
  have h1 : 0 < (5 / 2 : ℝ) * x * y * z + 8 * z ^ 3 := by positivity
  have h2 : 0 < (5 / 2 : ℝ) * x * y * z + 8 * x ^ 3 := by positivity
  have h3 : 0 ≤ (z-x)^2 * ((5 / 2 : ℝ) * x * y * z + 8 * y ^ 3) := by positivity
  have h12 : 0 ≤ (x-y)^2 * ((5 / 2 : ℝ) * x * y * z + 8 * z ^ 3) := by positivity
  have h23 : 0 ≤ (y-z)^2 * ((5 / 2 : ℝ) * x * y * z + 8 * x ^ 3) := by positivity
  have hz1 : (x-y)^2 * ((5 / 2 : ℝ) * x * y * z + 8 * z ^ 3) = 0 := by linarith
  have hz2 : (y-z)^2 * ((5 / 2 : ℝ) * x * y * z + 8 * x ^ 3) = 0 := by linarith
  have hsq1 : (x-y)^2 = 0 := (mul_eq_zero.mp hz1).resolve_right (ne_of_gt h1)
  have hsq2 : (y-z)^2 = 0 := (mul_eq_zero.mp hz2).resolve_right (ne_of_gt h2)
  constructor <;> nlinarith
lemma adjugate_rank_one (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : Rᵀ = R) (hdet : R.det = 0) (w : Fin 4 → ℝ)
    (hker : LinearMap.ker R.mulVecLin = Submodule.span ℝ {w})
    (hw0 : w 0 ≠ 0) :
    R.adjugate = (R.adjugate 0 0 / w 0 ^ 2) • vecMulVec w w := by
  have hcol (j : Fin 4) : ∃ a : ℝ, a • w = R.adjugate.col j := by
    apply Submodule.mem_span_singleton.mp
    rw [← hker]
    change R *ᵥ R.adjugate.col j = 0
    rw [← Matrix.col_mul_eq_mulVec_col, Matrix.mul_adjugate, hdet, zero_smul]
    rfl
  choose a ha using hcol
  have hs : R.adjugateᵀ = R.adjugate := by rw [Matrix.adjugate_transpose, hR]
  have hs' (i j : Fin 4) : R.adjugate i j = R.adjugate j i :=
    congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j i) hs
  have h0 : a 0 * w 0 = R.adjugate 0 0 := congrFun (ha 0) 0
  have hj (j : Fin 4) : a j * w 0 = a 0 * w j := by
    calc a j * w 0 = R.adjugate 0 j := congrFun (ha j) 0
         _ = R.adjugate j 0 := hs' 0 j
         _ = a 0 * w j := (congrFun (ha 0) j).symm
  have haf (j : Fin 4) : a j = R.adjugate 0 0 / w 0 ^ 2 * w j := by
    calc a j = (a 0 * w j) / w 0 := (eq_div_iff hw0).mpr (hj j)
         _ = (R.adjugate 0 0 / w 0 * w j) / w 0 := by
           rw [(eq_div_iff hw0).mpr h0]
         _ = R.adjugate 0 0 / w 0 ^ 2 * w j := by ring
  ext i j
  change R.adjugate i j = (R.adjugate 0 0 / w 0 ^ 2) * (w i * w j)
  calc R.adjugate i j = a j * w i := (congrFun (ha j) i).symm
       _ = (R.adjugate 0 0 / w 0 ^ 2) * (w i * w j) := by rw [haf]; ring

lemma adjugate_H_four : (H 4).adjugate = (1 / 4 : ℝ) • onesMat 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three,
      H, onesMat, Matrix.submatrix, Matrix.one_apply, Fin.succAbove]
lemma centered_adjugate (R : Matrix (Fin 4) (Fin 4) ℝ)
    (q : Fin 4 → ℝ) (c : ℝ) (h : R.adjugate = c • vecMulVec q q) :
    (R * H 4 * R).adjugate = (c / 4 * (∑ i, q i) ^ 2) • R.adjugate := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, adjugate_H_four, h]
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    onesMat, Matrix.of_apply, Fin.sum_univ_four]
  ring

lemma principal_minor_eq_adjugate (R : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    (R.submatrix i.succAbove i.succAbove).det = R.adjugate i i := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,
    show i.val + i.val = 2 * i.val by omega, pow_mul]
  norm_num

lemma pearson_minor (R : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    ((pearson R).submatrix i.succAbove i.succAbove).det =
      (∏ j : Fin 3, (rowLen R (i.succAbove j))⁻¹) ^ 2 *
        (R * H 4 * R).adjugate i i := by
  rw [pearson, minor_normalization, principal_minor_eq_adjugate]

lemma volume_product_update (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hd : ∀ i, rowLen R i ≠ 0) (C : ℝ)
    (hC : (R * H 4 * R).adjugate = C • R.adjugate) :
    (∏ i : Fin 3, ((pearson R).submatrix i.castSucc.succAbove i.castSucc.succAbove).det) *
      ((rowLen R 0 ^ 2 * rowLen R 1 ^ 2 * rowLen R 2 ^ 2) ^ 2 * rowLen R 3 ^ 6) =
    (∏ i : Fin 3, (R.submatrix i.castSucc.succAbove i.castSucc.succAbove).det) * C ^ 3 := by
  simp_rw [pearson_minor, hC, Matrix.smul_apply, smul_eq_mul,
    principal_minor_eq_adjugate]
  simp only [Fin.prod_univ_three]
  norm_num [Fin.succAbove]
  field_simp [hd]
lemma normalized_kernel (R : Matrix (Fin 4) (Fin 4) ℝ)
    (w : Fin 4 → ℝ)
    (hker : LinearMap.ker R.mulVecLin = Submodule.span ℝ {w})
    (hw : HasPositiveSupport w 3) (hw3 : w 3 = 0) :
    ∃ q : Fin 4 → ℝ, (∀ i : Fin 3, 0 < q i.castSucc) ∧ q 3 = 0 ∧
      (∑ i, q i) = 1 ∧ R *ᵥ q = 0 ∧
      LinearMap.ker R.mulVecLin = Submodule.span ℝ {q} := by
  have hp := support_positive w hw hw3
  let s : ℝ := ∑ i, w i
  have hs : 0 < s := by
    dsimp [s]
    rw [Fin.sum_univ_four, hw3]
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    norm_num at h0 h1 h2
    linarith
  let q : Fin 4 → ℝ := s⁻¹ • w
  have hqspan : Submodule.span ℝ {q} = Submodule.span ℝ {w} :=
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (ne_of_gt hs))) w
  have hwker : R *ᵥ w = 0 := by
    have h : w ∈ Submodule.span ℝ {w} := Submodule.mem_span_singleton_self w
    rw [← hker] at h
    exact h
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mul_pos (inv_pos.mpr hs) (hp i)
  · simp [q, hw3]
  · simp only [q, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (ne_of_gt hs)
  · simp [q, Matrix.mulVec_smul, hwker]
  · exact hker.trans hqspan.symm

lemma pair_bounds (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef)
    (h00 : M 0 0 = 1) (h11 : M 1 1 = 1) : -1 < M 0 1 ∧ M 0 1 < 1 := by
  have hs : M 1 0 = M 0 1 := by
    simpa using congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 1) hM.isHermitian.eq
  have hp := hM.dotProduct_mulVec_pos (x := ![1, 1, 0]) (by norm_num)
  have hm := hM.dotProduct_mulVec_pos (x := ![1, -1, 0]) (by norm_num)
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h00, h11, hs] at hp hm
  constructor <;> linarith

lemma triangle_entry_bounds (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) (q : Fin 4 → ℝ)
    (hker : LinearMap.ker R.mulVecLin = Submodule.span ℝ {q})
    (hq : ∀ i : Fin 3, 0 < q i.castSucc) :
    (-1 < R 0 1 ∧ R 0 1 < 1) ∧ (-1 < R 0 2 ∧ R 0 2 < 1) ∧
      (-1 < R 1 2 ∧ R 1 2 < 1) := by
  have h0 := principal_posDef R hR q hker 0 (ne_of_gt (hq 0))
  have h1 := principal_posDef R hR q hker 1 (ne_of_gt (hq 1))
  have h2 := principal_posDef R hR q hker 2 (ne_of_gt (hq 2))
  have b0 := pair_bounds _ h0 (hdiag _) (hdiag _)
  have b1 := pair_bounds _ h1 (hdiag _) (hdiag _)
  have b2 := pair_bounds _ h2 (hdiag _) (hdiag _)
  norm_num [Matrix.submatrix, Fin.succAbove] at b0 b1 b2
  exact ⟨b2, b1, b0⟩
lemma triangle_parameters (a b c q₀ q₁ q₂ : ℝ)
    (h₀ : 0 < q₀) (h₁ : 0 < q₁) (h₂ : 0 < q₂)
    (hsum : q₀ + q₁ + q₂ = 1)
    (ha : -1 < a) (hb : -1 < b) (hc : -1 < c)
    (e₀ : q₀ + a*q₁ + b*q₂ = 0)
    (e₁ : a*q₀ + q₁ + c*q₂ = 0)
    (e₂ : b*q₀ + c*q₁ + q₂ = 0) :
    (q₀ < 1/2 ∧ q₁ < 1/2 ∧ q₂ < 1/2) ∧
    a = (q₂^2-q₀^2-q₁^2)/(2*q₀*q₁) ∧
    b = (q₁^2-q₀^2-q₂^2)/(2*q₀*q₂) ∧
    c = (q₀^2-q₁^2-q₂^2)/(2*q₁*q₂) := by
  have ha' : 0 < a + 1 := by linarith
  have hb' : 0 < b + 1 := by linarith
  have hc' : 0 < c + 1 := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · nlinarith [mul_pos ha' h₁, mul_pos hb' h₂]
  · nlinarith [mul_pos ha' h₀, mul_pos hc' h₂]
  · nlinarith [mul_pos hb' h₀, mul_pos hc' h₁]
  · apply (eq_div_iff (by positivity)).mpr
    linear_combination q₀*e₀ + q₁*e₁ - q₂*e₂
  · apply (eq_div_iff (by positivity)).mpr
    linear_combination q₀*e₀ + q₂*e₂ - q₁*e₁
  · apply (eq_div_iff (by positivity)).mpr
    linear_combination q₁*e₁ + q₂*e₂ - q₀*e₀
set_option maxHeartbeats 4000000 in
lemma plane_bounds (q₀ q₁ q₂ : ℝ)
    (h₀ : 0 < q₀) (h₁ : 0 < q₁) (h₂ : 0 < q₂)
    (u₀ : q₀ < 1/2) (u₁ : q₁ < 1/2) (u₂ : q₂ < 1/2)
    (hsum : q₀ + q₁ + q₂ = 1) :
    let a := (q₂^2-q₀^2-q₁^2)/(2*q₀*q₁)
    let b := (q₁^2-q₀^2-q₂^2)/(2*q₀*q₂)
    let c := (q₀^2-q₁^2-q₂^2)/(2*q₁*q₂)
    let B₀ := 1+a^2+b^2-(1+a+b)^2/3
    let B₁ := 1+a^2+c^2-(1+a+c)^2/3
    let B₂ := 1+b^2+c^2-(1+b+c)^2/3
    let T := 1-(a+b+c)/3
    let D := (1-c^2)/(3*q₀^2)
    let Q := q₀^2+q₁^2+q₂^2
    0 < T ∧ 0 < D ∧ T^3 ≤ B₀*B₁*B₂ ∧
      3/4*(1+Q)*D ≤ T^2 ∧
      (3/4*(1+Q)*D = T^2 → q₀ = q₁ ∧ q₁ = q₂) := by
  dsimp only
  set a := (q₂^2-q₀^2-q₁^2)/(2*q₀*q₁)
  set b := (q₁^2-q₀^2-q₂^2)/(2*q₀*q₂)
  set c := (q₀^2-q₁^2-q₂^2)/(2*q₁*q₂)
  set B₀ := 1+a^2+b^2-(1+a+b)^2/3
  set B₁ := 1+a^2+c^2-(1+a+c)^2/3
  set B₂ := 1+b^2+c^2-(1+b+c)^2/3
  set T := 1-(a+b+c)/3
  set D := (1-c^2)/(3*q₀^2)
  set Q := q₀^2+q₁^2+q₂^2
  let x := 1-2*q₀
  let y := 1-2*q₁
  let z := 1-2*q₂
  let p := x*y+x*z+y*z
  let r := x*y*z
  let P := 8*((p^2-r)^3-2*r*(p^2-r)^2+4*p*r^2*(p^2-r)-8*r^4)-p^3*(p-r)^3
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hz : 0 < z := by dsimp [z]; linarith
  have hxyz : x+y+z=1 := by dsimp [x,y,z]; linarith
  have hq₂ : q₂ = 1-q₀-q₁ := by linarith
  have hn₀ := ne_of_gt h₀
  have hn₁ := ne_of_gt h₁
  have hn₂ := ne_of_gt h₂
  have hn' : 1-q₀-q₁ ≠ 0 := by rw [← hq₂]; exact hn₂
  have hden : p-r = 8*q₀*q₁*q₂ := by
    dsimp [p,r,x,y,z]
    rw [hq₂]
    ring
  have hdpos : 0 < p-r := by rw [hden]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hpol := plane_polynomial_bounds x y z hx hy hz
  dsimp only at hpol
  rw [hxyz] at hpol
  norm_num only [one_pow, one_mul] at hpol
  have hP : 0 ≤ P := hpol.1
  have hS : 0 ≤ 8*p^2-9*(3-p)*r := by simpa using hpol.2
  have hT : T = 4*p/(3*(p-r)) := by
    rw [hden]
    dsimp [T,a,b,c,p,x,y,z]
    rw [hq₂]
    field_simp [hn₀,hn₁,hn']
    ring
  have hD : D = 16*r/(3*(p-r)^2) := by
    rw [hden]
    dsimp [D,c,r,x,y,z]
    rw [hq₂]
    field_simp [hn₀,hn₁,hn']
    ring
  have hgap₁ : B₀*B₁*B₂-T^3 = 64*P/(27*(p-r)^6) := by
    rw [hden]
    dsimp [B₀,B₁,B₂,T,a,b,c,P,p,r,x,y,z]
    rw [hq₂]
    field_simp [hn₀,hn₁,hn']
    ring
  have hgap₂ : T^2-3/4*(1+Q)*D = 2*(8*p^2-9*(3-p)*r)/(9*(p-r)^2) := by
    rw [hden]
    dsimp [T,D,Q,a,b,c,p,r,x,y,z]
    rw [hq₂]
    field_simp [hn₀,hn₁,hn']
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hT]
    positivity
  · rw [hD]
    positivity
  · have hnonneg : 0 ≤ B₀*B₁*B₂-T^3 := by rw [hgap₁]; positivity
    linarith
  · have hnonneg : 0 ≤ T^2-3/4*(1+Q)*D := by rw [hgap₂]; positivity
    linarith
  · intro heq
    have hg : 2*(8*p^2-9*(3-p)*r)/(9*(p-r)^2) = 0 := by rw [← hgap₂, heq]; ring
    have hS0 : 8*p^2-9*(3-p)*r = 0 := by
      have hn : 9*(p-r)^2 ≠ 0 := by positivity
      have hh := (div_eq_zero_iff.mp hg).resolve_right hn
      linarith
    have hEq := second_gap_eq_zero x y z hx hy hz (by
      rw [hxyz]
      simpa using hS0)
    dsimp [x,y,z] at hEq
    constructor <;> linarith [hEq.1,hEq.2]
lemma scalar_descent (C D T Q b₀ b₁ b₂ d₀ d₁ d₂ d₃ : ℝ)
    (hC : 0 < C) (hD : 0 < D) (hT : 0 < T) (_hQ : 0 ≤ Q)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hd₀ : b₀ ≤ d₀) (hd₁ : b₁ ≤ d₁) (hd₂ : b₂ ≤ d₂) (hd₃ : 0 < d₃)
    (hCD : C ≤ 3/4*D) (hB : T^3 ≤ b₀*b₁*b₂)
    (hTD : 3/4*(1+Q)*D ≤ T^2) (hfour : 1 ≤ (1+Q)*d₃) :
    C^3 ≤ (d₀*d₁*d₂)^2*d₃^3 ∧
    (C^3 = (d₀*d₁*d₂)^2*d₃^3 → C = 3/4*D ∧ 3/4*(1+Q)*D = T^2) := by
  have hdp₀ : 0 ≤ d₀ := hb₀.trans hd₀
  have hdp₁ : 0 ≤ d₁ := hb₁.trans hd₁
  have hdp₂ : 0 ≤ d₂ := hb₂.trans hd₂
  have hprod : b₀*b₁*b₂ ≤ d₀*d₁*d₂ :=
    mul_le_mul (mul_le_mul hd₀ hd₁ hb₁ hdp₀) hd₂ hb₂ (mul_nonneg hdp₀ hdp₁)
  have hTprod := hB.trans hprod
  have hbefore : 3/4*D ≤ (3/4*(1+Q)*D)*d₃ := by
    have hmul := mul_le_mul_of_nonneg_left hfour (show 0 ≤ (3/4:ℝ)*D by positivity)
    convert hmul using 1 <;> ring
  have hafter : (3/4*(1+Q)*D)*d₃ ≤ T^2*d₃ :=
    mul_le_mul_of_nonneg_right hTD hd₃.le
  have hDbound := hbefore.trans hafter
  have hCbound := hCD.trans hDbound
  have hcube := pow_le_pow_left₀ hC.le hCbound 3
  have hden : (T^2*d₃)^3 ≤ (d₀*d₁*d₂)^2*d₃^3 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ T^3) hTprod 2)
      (by positivity : 0 ≤ d₃^3)
    convert h using 1
    ring
  refine ⟨hcube.trans hden, ?_⟩
  intro heq
  have heqpow : C^3 = (T^2*d₃)^3 := le_antisymm hcube (by rw [heq]; exact hden)
  have heqC : C = T^2*d₃ := (pow_left_inj₀ hC.le (by positivity) (by decide : (3:ℕ)≠0)).mp heqpow
  have heqD : C = 3/4*D := le_antisymm hCD (by linarith [hDbound])
  have hmiddle : (3/4*(1+Q)*D)*d₃ = T^2*d₃ := by linarith
  exact ⟨heqD, mul_right_cancel₀ (ne_of_gt hd₃) hmiddle⟩

lemma fourth_row_bound (q₀ q₁ q₂ u v w : ℝ)
    (hsum : q₀+q₁+q₂=1) (hker : q₀*u+q₁*v+q₂*w=0) :
    1 ≤ (1+q₀^2+q₁^2+q₂^2) * (1+u^2+v^2+w^2-(1+u+v+w)^2/4) := by
  let m := (1+u+v+w)/4
  let x : Fin 4 → ℝ := ![u-m,v-m,w-m,1-m]
  let y : Fin 4 → ℝ := ![-q₀,-q₁,-q₂,1]
  have hdot : ∑ i, x i*y i = 1 := by
    norm_num [x,y,Fin.sum_univ_four]
    linear_combination m*hsum - hker
  have hx : ∑ i, (x i)^2 = 1+u^2+v^2+w^2-(1+u+v+w)^2/4 := by
    norm_num [x,m,Fin.sum_univ_four]
    ring
  have hy : ∑ i, (y i)^2 = 1+q₀^2+q₁^2+q₂^2 := by
    norm_num [y,Fin.sum_univ_four]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [hdot, hx, hy] at h
  simpa only [one_pow, mul_comm] using h

lemma rowLenSq_variance (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : ∀ i j, R i j = R j i) (i : Fin 4) :
    rowLenSq R i = (∑ j, R i j ^ 2) - (∑ j, R i j)^2/4 := by
  simp only [rowLenSq, Matrix.mul_apply, Fin.sum_univ_four, H, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, onesMat, Matrix.of_apply]
  norm_num
  rw [hs 0 i, hs 1 i, hs 2 i, hs 3 i]
  ring
lemma three_variance_nonneg (a b : ℝ) :
    0 ≤ 1+a^2+b^2-(1+a+b)^2/3 := by
  nlinarith only [sq_nonneg (1-a), sq_nonneg (1-b), sq_nonneg (a-b)]

lemma minor_gap_bound (c v w : ℝ) (hc : -1 < c ∧ c < 1) :
    1-c^2-v^2-w^2+2*c*v*w ≤ 1-c^2 := by
  have hcc : 0 ≤ 1-c^2 := by nlinarith only [hc.1,hc.2]
  nlinarith only [sq_nonneg (v-c*w), mul_nonneg hcc (sq_nonneg w)]

lemma volume_criterion (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hmin : ∀ i : Fin 3, 0 < (R.submatrix i.castSucc.succAbove i.castSucc.succAbove).det)
    (hd : ∀ i, 0 < rowLen R i) (C : ℝ) (hC : 0 < C)
    (hcenter : (R*H 4*R).adjugate = C • R.adjugate)
    (hden : C^3 ≤ (rowLen R 0^2 * rowLen R 1^2 * rowLen R 2^2)^2 * (rowLen R 3^2)^3) :
    supportThreeVolume (pearson R) ≤ supportThreeVolume R ∧
      (supportThreeVolume (pearson R) = supportThreeVolume R →
        C^3 = (rowLen R 0^2 * rowLen R 1^2 * rowLen R 2^2)^2 * (rowLen R 3^2)^3) := by
  let A := ∏ i : Fin 3, (R.submatrix i.castSucc.succAbove i.castSucc.succAbove).det
  let A' := ∏ i : Fin 3, ((pearson R).submatrix i.castSucc.succAbove i.castSucc.succAbove).det
  let den := (rowLen R 0^2 * rowLen R 1^2 * rowLen R 2^2)^2 * (rowLen R 3^2)^3
  have hA : 0 < A := Finset.prod_pos (fun i _ => hmin i)
  have hdpos : 0 < den := by
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    have h3 := hd 3
    dsimp [den]
    positivity
  have hupdate : A'*den = A*C^3 := by
    convert volume_product_update R (fun i => ne_of_gt (hd i)) C hcenter using 1
    dsimp [A,A',den]
    ring
  have hA' : 0 < A' := pos_of_mul_pos_left (by rw [hupdate]; positivity) hdpos.le
  have hle : A' ≤ A := by
    apply (mul_le_mul_iff_left₀ hdpos).mp
    calc A'*den = A*C^3 := hupdate
         _ ≤ A*den := mul_le_mul_of_nonneg_left hden hA.le
  refine ⟨Real.rpow_le_rpow hA'.le hle (by norm_num), ?_⟩
  intro heq
  have hAA : A' = A := (Real.rpow_left_inj hA'.le hA.le (by norm_num : (1/3:ℝ)≠0)).mp heq
  rw [hAA] at hupdate
  exact (mul_left_cancel₀ (ne_of_gt hA) hupdate).symm
set_option maxHeartbeats 4000000 in
lemma one_step (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (hrank : R.rank = 3) (w₀ : Fin 4 → ℝ)
    (hker₀ : LinearMap.ker R.mulVecLin = Submodule.span ℝ {w₀})
    (hw₀ : HasPositiveSupport w₀ 3) (hw₃ : w₀ 3 = 0) :
    supportThreeVolume (pearson R) ≤ supportThreeVolume R ∧
      (supportThreeVolume (pearson R) = supportThreeVolume R → R = FPC.U) := by
  obtain ⟨q,hq,hq₃,hqsum,hqker,hker⟩ := normalized_kernel R w₀ hker₀ hw₀ hw₃
  have hp₀ : 0 < q 0 := hq 0
  have hp₁ : 0 < q 1 := hq 1
  have hp₂ : 0 < q 2 := hq 2
  have hsum : q 0+q 1+q 2=1 := by simpa [Fin.sum_univ_four,hq₃] using hqsum
  have hs (i j : Fin 4) : R i j = R j i := by
    simpa using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A j i) hR.1.isHermitian.eq
  let a := R 0 1
  let b := R 0 2
  let c := R 1 2
  let u := R 0 3
  let v := R 1 3
  let w := R 2 3
  have hshape : R = !![1,a,b,u; a,1,c,v; b,c,1,w; u,v,w,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [a,b,c,u,v,w,hR.2.1]
    all_goals exact hs _ _
  have habc := triangle_entry_bounds R hR.1 hR.2.1 q hker hq
  change (-1<a ∧ a<1) ∧ (-1<b ∧ b<1) ∧ (-1<c ∧ c<1) at habc
  have e₀ : q 0+a*q 1+b*q 2=0 := by
    have hh := congrFun hqker 0
    simpa [hshape,Matrix.mulVec,dotProduct,Fin.sum_univ_four,hq₃] using hh
  have e₁ : a*q 0+q 1+c*q 2=0 := by
    have hh := congrFun hqker 1
    simpa [hshape,Matrix.mulVec,dotProduct,Fin.sum_univ_four,hq₃] using hh
  have e₂ : b*q 0+c*q 1+q 2=0 := by
    have hh := congrFun hqker 2
    simpa [hshape,Matrix.mulVec,dotProduct,Fin.sum_univ_four,hq₃] using hh
  have e₃ : q 0*u+q 1*v+q 2*w=0 := by
    have hh := congrFun hqker 3
    simpa [hshape,Matrix.mulVec,dotProduct,Fin.sum_univ_four,hq₃,mul_comm] using hh
  obtain ⟨⟨hu₀,hu₁,hu₂⟩,ha,hb,hc⟩ := triangle_parameters a b c (q 0) (q 1) (q 2)
    hp₀ hp₁ hp₂ hsum habc.1.1 habc.2.1.1 habc.2.2.1 e₀ e₁ e₂
  let B₀ := 1+a^2+b^2-(1+a+b)^2/3
  let B₁ := 1+a^2+c^2-(1+a+c)^2/3
  let B₂ := 1+b^2+c^2-(1+b+c)^2/3
  let T := 1-(a+b+c)/3
  let D₀ := (1-c^2)/(3*(q 0)^2)
  let Q := (q 0)^2+(q 1)^2+(q 2)^2
  have hplane := plane_bounds (q 0) (q 1) (q 2) hp₀ hp₁ hp₂ hu₀ hu₁ hu₂ hsum
  dsimp only at hplane
  rw [← ha,← hb,← hc] at hplane
  change 0<T ∧ 0<D₀ ∧ T^3≤B₀*B₁*B₂ ∧ 3/4*(1+Q)*D₀≤T^2 ∧
    (3/4*(1+Q)*D₀=T^2 → q 0=q 1 ∧ q 1=q 2) at hplane
  let d := rowLenSq R
  have hdexpr : d = ![1+a^2+b^2+u^2-(1+a+b+u)^2/4,
      1+a^2+c^2+v^2-(1+a+c+v)^2/4,
      1+b^2+c^2+w^2-(1+b+c+w)^2/4,
      1+u^2+v^2+w^2-(1+u+v+w)^2/4] := by
    ext i
    dsimp [d]
    rw [rowLenSq_variance R hs]
    fin_cases i <;> norm_num [hshape,Fin.sum_univ_four] <;> ring
  have hb₀ : 0≤B₀ := three_variance_nonneg a b
  have hb₁ : 0≤B₁ := three_variance_nonneg a c
  have hb₂ : 0≤B₂ := three_variance_nonneg b c
  have hbd₀ : B₀≤d 0 := by
    rw [hdexpr]
    norm_num
    dsimp [B₀]
    nlinarith only [sq_nonneg (u-(1+a+b)/3)]
  have hbd₁ : B₁≤d 1 := by
    rw [hdexpr]
    norm_num
    dsimp [B₁]
    nlinarith only [sq_nonneg (v-(1+a+c)/3)]
  have hbd₂ : B₂≤d 2 := by
    rw [hdexpr]
    norm_num
    dsimp [B₂]
    nlinarith only [sq_nonneg (w-(1+b+c)/3)]
  have hfour : 1≤(1+Q)*d 3 := by
    simpa [hdexpr,Q,add_assoc] using fourth_row_bound (q 0) (q 1) (q 2) u v w hsum e₃
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR
  have hdpos (i : Fin 4) : 0<d i := Real.sqrt_pos.mp (hd i)
  have hsq (i : Fin 4) : rowLen R i^2=d i := Real.sq_sqrt (hdpos i).le
  have hmin (i : Fin 3) : 0<(R.submatrix i.castSucc.succAbove i.castSucc.succAbove).det :=
    (principal_posDef R hR.1 q hker i.castSucc (ne_of_gt (hq i))).det_pos
  have hAdjpos : 0<R.adjugate 0 0 := by
    have hh := (principal_posDef R hR.1 q hker (0 : Fin 4) (ne_of_gt hp₀)).det_pos
    rwa [principal_minor_eq_adjugate] at hh
  have hdet : R.det=0 := by
    by_contra hh
    have h := Matrix.rank_of_det_ne_zero hh
    norm_num [hrank] at h
  let C := R.adjugate 0 0/(q 0)^2/4
  have hC : 0<C := by dsimp [C]; positivity
  have hadj := adjugate_rank_one R (by ext i j; exact hs j i) hdet q hker (ne_of_gt hp₀)
  have hcenter : (R*H 4*R).adjugate=C • R.adjugate := by
    simpa [hqsum,C] using centered_adjugate R q (R.adjugate 0 0/(q 0)^2) hadj
  have hMinor : R.adjugate 0 0=1-c^2-v^2-w^2+2*c*v*w := by
    rw [← principal_minor_eq_adjugate]
    norm_num [hshape,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
    ring
  have hMinorLe : R.adjugate 0 0≤1-c^2 := by
    rw [hMinor]
    exact minor_gap_bound c v w habc.2.2
  have hCD : C≤3/4*D₀ := by
    have he : (3/4:ℝ)*D₀=(1-c^2)/(q 0)^2/4 := by dsimp [D₀]; ring
    rw [he]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hMinorLe (sq_nonneg (q 0))) (by norm_num)
  have hscalar := scalar_descent C D₀ T Q B₀ B₁ B₂ (d 0) (d 1) (d 2) (d 3)
    hC hplane.2.1 hplane.1 (by dsimp [Q]; positivity) hb₀ hb₁ hb₂ hbd₀ hbd₁ hbd₂
    (hdpos 3) hCD hplane.2.2.1 hplane.2.2.2.1 hfour
  have hvol := volume_criterion R hmin hd C hC hcenter (by simpa only [hsq] using hscalar.1)
  refine ⟨hvol.1, ?_⟩
  intro heq
  have hdenEq : C^3=(d 0*d 1*d 2)^2*(d 3)^3 := by simpa only [hsq] using hvol.2 heq
  obtain ⟨hCeq,hTeq⟩ := hscalar.2 hdenEq
  obtain ⟨hq01,hq12⟩ := hplane.2.2.2.2 hTeq
  have hq0 : q 0=1/3 := by linarith only [hsum,hq01,hq12]
  have hq1 : q 1=1/3 := by linarith only [hq0,hq01]
  have hq2 : q 2=1/3 := by linarith only [hq1,hq12]
  have ha0 : a=-1/2 := by rw [ha,hq0,hq1,hq2]; norm_num
  have hb0 : b=-1/2 := by rw [hb,hq0,hq1,hq2]; norm_num
  have hc0 : c=-1/2 := by rw [hc,hq0,hq1,hq2]; norm_num
  have hcross : v^2+w^2+v*w=0 := by
    dsimp [C,D₀] at hCeq
    rw [hMinor,hc0,hq0] at hCeq
    norm_num at hCeq
    nlinarith only [hCeq]
  have hv0 : v=0 := by nlinarith only [hcross,sq_nonneg (v+w),sq_nonneg w]
  have hw0 : w=0 := by rw [hv0] at hcross; nlinarith only [hcross]
  have hu0 : u=0 := by rw [hq0,hq1,hq2,hv0,hw0] at e₃; linarith only [e₃]
  rw [hshape,ha0,hb0,hc0,hu0,hv0,hw0]
  rfl

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k, (R k).rank = 3) →
  (∀ k, ∃ w : Fin 4 → ℝ,
    LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
    GC4.HasPositiveSupport w 3 ∧ w 3 = 0) →
  ∀ k : ℕ,
    GC4.supportThreeVolume (R (k + 1)) ≤ GC4.supportThreeVolume (R k) ∧
    (GC4.supportThreeVolume (R (k + 1)) = GC4.supportThreeVolume (R k) →
      pearson (R k) = R k ∧ R k ∈ FPC.Orb FPC.U) := by
  intro R horbit hrank hsupport k
  obtain ⟨w,hker,hw,hw3⟩ := hsupport k
  rw [horbit.2 k]
  obtain ⟨hle,heq⟩ := one_step (R k) (horbit.1 k) (hrank k) w hker hw hw3
  refine ⟨hle, ?_⟩
  intro h
  have hU := heq h
  rw [hU]
  refine ⟨?_, ⟨Equiv.refl (Fin 4), rfl⟩⟩
  apply sub_eq_zero.mp
  apply FixedPoints.FPC.zero_exact_residuals_rational_representatives
  · simp [FPC.U]
  · intro i
    fin_cases i
    · exact ⟨0,1,by norm_num [FPC.U]⟩
    · exact ⟨0,1,by norm_num [FPC.U]⟩
    · exact ⟨0,2,by norm_num [FPC.U]⟩
    · exact ⟨0,3,by norm_num [FPC.U]⟩

end FixedPoints.Proofs.GC4.volume_monotonicity
