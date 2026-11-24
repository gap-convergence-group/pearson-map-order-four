import Mathlib
import FixedPoints.Helpers.N4.Coord
import FixedPoints.Helpers.N4.Basic

/-!
# The derivative of the iterates of the Pearson map at the identity matrix has rank five

Used by the transfer lemma of the order-four outline (`GC4.transfer_small_sets`): the leading `5 × 5`
minor of the matrix of the derivative of `coordMap^[k]` at `0` (the coordinates of the identity
matrix) is nonzero for every `k`, and a nonzero leading minor forces rank at least five.
-/

open Matrix
open FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4 FixedPoints.Helpers.N4Coord

namespace FixedPoints.Helpers.N4Rank
noncomputable def vT : Fin 6 → ℝ := fun _ => -1 / 3

lemma corr_zero : corrOfVec (0 : Fin 6 → ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [corrOfVec]

lemma corr_vT : corrOfVec vT = FPC.T := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [corrOfVec, vT, FPC.T, onesMat, Matrix.one_apply]

lemma zero_mem_domain : (0 : Fin 6 → ℝ) ∈ coordDomain := by
  intro i
  rw [corr_zero, Matrix.one_mul, Matrix.mul_one]
  norm_num [H, onesMat, Matrix.one_apply]

lemma vT_mem_domain : vT ∈ coordDomain := by
  intro i
  rw [corr_vT]
  fin_cases i <;> norm_num [FPC.T, H, onesMat, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

lemma rowLen_one_mul (i j : Fin 4) :
    rowLen (1 : Matrix (Fin 4) (Fin 4) ℝ) i * rowLen 1 j = 3 / 4 := by
  have h (a : Fin 4) : rowLen (1 : Matrix (Fin 4) (Fin 4) ℝ) a = Real.sqrt (3 / 4) := by
    norm_num [rowLen, rowLenSq, H, onesMat, Matrix.one_apply]
  rw [h, h, ← sq]
  exact Real.sq_sqrt (by norm_num)

lemma pearson_one : pearson (1 : Matrix (Fin 4) (Fin 4) ℝ) = FPC.T := by
  ext i j
  rw [pearson_entry, rowLen_one_mul, Matrix.one_mul, Matrix.mul_one]
  by_cases hij : i = j <;> simp [H, FPC.T, onesMat, hij] <;> norm_num

lemma coordMap_zero : coordMap (0 : Fin 6 → ℝ) = vT := by
  change offVec (pearson (corrOfVec 0)) = vT
  rw [corr_zero, pearson_one]
  ext i
  fin_cases i <;> norm_num [offVec, FPC.T, onesMat, vT, Matrix.one_apply]

lemma coordMap_vT : coordMap vT = vT := by
  change offVec (pearson (corrOfVec vT)) = vT
  rw [corr_vT, pearson_T]
  ext i
  fin_cases i <;> norm_num [offVec, FPC.T, onesMat, vT, Matrix.one_apply]

lemma fderiv_vT (z : Fin 6 → ℝ) : fderiv ℝ coordMap vT z = JT *ᵥ z := by
  rw [coord_fderiv_apply _ _ vT_mem_domain, corr_vT, derivative_T]

set_option maxHeartbeats 1000000 in
lemma fderiv_zero (z : Fin 6 → ℝ) :
    fderiv ℝ coordMap (0 : Fin 6 → ℝ) z = (4 / 3 : ℝ) • (JT *ᵥ z) := by
  rw [coord_fderiv_apply _ _ zero_mem_domain, corr_zero]
  ext i
  fin_cases i <;>
    simp only [offVec, entryDerivative, pow_two, rowLen_one_mul, pearson_one,
      Matrix.mul_one, Matrix.one_mul] <;>
    norm_num [delta, FPC.T, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.cons_val, JT, Matrix.vecMul, Matrix.mulVec, dotProduct] <;> ring
lemma JT_sum (z : Fin 6 → ℝ) : ∑ i, (JT *ᵥ z) i = 0 := by
  norm_num [JT, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

lemma JT_kernel (z : Fin 6 → ℝ) (hz : JT *ᵥ z = 0) : ∀ i, z i = z 5 := by
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  have h2 := congrFun hz 2
  have h3 := congrFun hz 3
  have h4 := congrFun hz 4
  have h5 := congrFun hz 5
  norm_num [JT, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  intro i
  fin_cases i <;> norm_num <;> linarith

lemma JT_kernel_sum (z : Fin 6 → ℝ) (hs : ∑ i, z i = 0)
    (hz : JT *ᵥ z = 0) : z = 0 := by
  have hc := JT_kernel z hz
  have h5 : z 5 = 0 := by
    simpa only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using hs
  ext i
  exact (hc i).trans h5

lemma zero_derivative_sum (z : Fin 6 → ℝ) :
    ∑ i, (fderiv ℝ coordMap (0 : Fin 6 → ℝ) z) i = 0 := by
  rw [fderiv_zero]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, JT_sum, mul_zero]

lemma zero_derivative_kernel (z : Fin 6 → ℝ) (hlast : z 5 = 0)
    (hz : fderiv ℝ coordMap (0 : Fin 6 → ℝ) z = 0) : z = 0 := by
  have hJ : JT *ᵥ z = 0 := by
    rw [fderiv_zero] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  ext i
  exact (JT_kernel z hJ i).trans hlast

lemma rank_of_minor (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
    (h : ((LinearMap.toMatrix' L.toLinearMap).submatrix
      (Fin.castSucc : Fin 5 → Fin 6) Fin.castSucc).det ≠ 0) :
    5 ≤ Module.finrank ℝ (LinearMap.range L.toLinearMap) := by
  have hr := Matrix.rank_submatrix_le (LinearMap.toMatrix' L.toLinearMap)
    (Fin.castSucc : Fin 5 → Fin 6) (Fin.castSucc : Fin 5 → Fin 6)
  rw [Matrix.rank_of_det_ne_zero h] at hr
  have heq : (LinearMap.toMatrix' L.toLinearMap).mulVecLin = L.toLinearMap := by
    apply LinearMap.ext
    intro z
    exact LinearMap.toMatrix'_mulVec L.toLinearMap z
  change 5 ≤ Module.finrank ℝ (LinearMap.range
    (LinearMap.toMatrix' L.toLinearMap).mulVecLin) at hr
  rw [heq] at hr
  exact hr
lemma iterate_derivative (k : ℕ) :
    fderiv ℝ (coordMap^[k + 1]) (0 : Fin 6 → ℝ) =
      ((fderiv ℝ coordMap vT)^k).comp (fderiv ℝ coordMap 0) := by
  have h0 : DifferentiableAt ℝ coordMap (0 : Fin 6 → ℝ) :=
    coordinate_map_differentiable.differentiableAt
      (coordinate_domain_open.mem_nhds zero_mem_domain)
  have ht : DifferentiableAt ℝ coordMap vT :=
    coordinate_map_differentiable.differentiableAt
      (coordinate_domain_open.mem_nhds vT_mem_domain)
  have hi : HasFDerivAt (coordMap^[k]) ((fderiv ℝ coordMap vT)^k)
      (coordMap (0 : Fin 6 → ℝ)) := by
    rw [coordMap_zero]
    exact ht.hasFDerivAt.iterate coordMap_vT k
  rw [Function.iterate_succ]
  exact (hi.comp 0 h0.hasFDerivAt).fderiv

lemma vT_power_sum (k : ℕ) (z : Fin 6 → ℝ) (hs : ∑ i, z i = 0) :
    ∑ i, (((fderiv ℝ coordMap vT)^k) z) i = 0 := by
  cases k with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hs
  | succ k =>
    rw [pow_succ', mul_apply_eq_comp, fderiv_vT]
    exact JT_sum _

lemma vT_power_kernel (k : ℕ) (z : Fin 6 → ℝ) (hs : ∑ i, z i = 0) :
    ((fderiv ℝ coordMap vT)^k) z = 0 → z = 0 := by
  induction k with
  | zero => simpa only [pow_zero, one_apply_eq_self] using (fun h : z = 0 => h)
  | succ k ih =>
    intro hz
    apply ih
    apply JT_kernel_sum _ (vT_power_sum k z hs)
    simpa only [pow_succ', mul_apply_eq_comp, fderiv_vT] using hz

lemma iterate_derivative_sum (k : ℕ) (z : Fin 6 → ℝ) :
    ∑ i, (fderiv ℝ (coordMap^[k + 1]) (0 : Fin 6 → ℝ) z) i = 0 := by
  rw [iterate_derivative, ContinuousLinearMap.comp_apply]
  exact vT_power_sum k _ (zero_derivative_sum z)

lemma iterate_derivative_kernel (k : ℕ) (z : Fin 6 → ℝ) (hlast : z 5 = 0)
    (hz : fderiv ℝ (coordMap^[k + 1]) (0 : Fin 6 → ℝ) z = 0) : z = 0 := by
  apply zero_derivative_kernel z hlast
  apply vT_power_kernel k _ (zero_derivative_sum z)
  simpa only [iterate_derivative, ContinuousLinearMap.comp_apply] using hz

lemma minor_ne_zero (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
    (hs : ∀ z, ∑ i, L z i = 0)
    (hk : ∀ z, z 5 = 0 → L z = 0 → z = 0) :
    ((LinearMap.toMatrix' L.toLinearMap).submatrix
      (Fin.castSucc : Fin 5 → Fin 6) Fin.castSucc).det ≠ 0 := by
  intro hdet
  obtain ⟨y, hy, hmy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let z : Fin 6 → ℝ := Fin.snoc y 0
  have hlast : z 5 = 0 := Fin.snoc_last _ _
  have hfirst (i : Fin 5) : L z i.castSucc = 0 := by
    have hm := congrFun hmy i
    change L.toLinearMap z i.castSucc = 0
    rw [← LinearMap.toMatrix'_mulVec L.toLinearMap z]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] at hm ⊢
    rw [Fin.sum_univ_castSucc]
    simpa only [z, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Pi.zero_apply] using hm
  have hL : L z = 0 := by
    have hsum := hs z
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [hfirst, Finset.sum_const_zero, zero_add] at hsum
    ext i
    refine Fin.lastCases ?_ (fun j => hfirst j) i
    exact hsum
  have hz := hk z hlast hL
  apply hy
  ext i
  have hi := congrFun hz i.castSucc
  simpa [z] using hi
/-- (1) For every `k`, the leading `5 × 5` minor of the matrix of the derivative of `coordMap^[k]`
at `0` is nonzero. (2) A continuous linear map of `ℝ⁶` whose matrix has a nonzero leading `5 × 5`
minor has rank at least five. -/
theorem rank_facts :
    (∀ k : ℕ,
      ((LinearMap.toMatrix' (fderiv ℝ (coordMap^[k]) (0 : Fin 6 → ℝ)).toLinearMap).submatrix
        (Fin.castSucc : Fin 5 → Fin 6) Fin.castSucc).det ≠ 0) ∧
    (∀ L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ),
      ((LinearMap.toMatrix' L.toLinearMap).submatrix
        (Fin.castSucc : Fin 5 → Fin 6) Fin.castSucc).det ≠ 0 →
      5 ≤ Module.finrank ℝ (LinearMap.range L.toLinearMap)) := by
  constructor
  · intro k
    cases k with
    | zero =>
      simp only [Function.iterate_zero, fderiv_id, ContinuousLinearMap.coe_id,
        LinearMap.toMatrix'_id]
      rw [Matrix.submatrix_one _ (Fin.castSucc_injective _), Matrix.det_one]
      norm_num
    | succ k =>
      exact minor_ne_zero _ (iterate_derivative_sum k) (iterate_derivative_kernel k)
  · exact rank_of_minor

end FixedPoints.Helpers.N4Rank
