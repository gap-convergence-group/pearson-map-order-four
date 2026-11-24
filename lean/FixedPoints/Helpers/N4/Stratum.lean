import Mathlib
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Helpers.N4.RankStart

/-!
# The rank-three stratum is a regular level set of the determinant

In the six off-diagonal coordinates `v`, the correlation matrices of rank three are, near each of
them, exactly the zero set of `v ↦ det (GC4.corrOfVec v)`, and the derivative of this function does
not vanish there. With the analyticity of the determinant (`N4RankStart.corrOfVec_det_analytic`)
this is the sense in which the rank-three stratum is a smooth five-dimensional real-analytic
manifold.
-/

open Set Matrix FixedPoints FixedPoints.GC4

namespace FixedPoints.Helpers.N4Stratum
/-! ### Linear algebra for a symmetric `4 × 4` matrix -/

/-- The quadratic form of `M` is positive at every nonzero vector of the coordinate hyperplane
`x i = 0`. -/
def PosOnHyperplane (M : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) : Prop :=
  ∀ x : Fin 4 → ℝ, x i = 0 → x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x

/-- A `4 × 4` matrix of rank three has determinant zero. -/
lemma det_eq_zero_of_rank_eq_three {M : Matrix (Fin 4) (Fin 4) ℝ} (hrank : M.rank = 3) :
    M.det = 0 := by
  by_contra hdet
  have h := Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).mpr (IsUnit.mk0 _ hdet))
  rw [hrank, Fintype.card_fin] at h
  omega

/-- The kernel of a `4 × 4` matrix has dimension `4 - rank`. -/
lemma finrank_ker_add_rank (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 4 := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h
  exact h

/-- A positive semidefinite `4 × 4` matrix of rank three is positive on some coordinate
hyperplane: take a coordinate at which the generator of the kernel does not vanish. -/
lemma exists_posOnHyperplane {M : Matrix (Fin 4) (Fin 4) ℝ} (hpsd : M.PosSemidef)
    (hrank : M.rank = 3) : ∃ i, PosOnHyperplane M i := by
  have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
    have h := finrank_ker_add_rank M
    omega
  obtain ⟨⟨w, hw⟩, hw0, hspan⟩ := finrank_eq_one_iff'.mp hker
  have hw0' : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw0'
  refine ⟨i, fun x hxi hx0 => ?_⟩
  have hnn : 0 ≤ x ⬝ᵥ M *ᵥ x := by simpa using hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnn (fun h0 => hx0 ?_)
  have hMx : M *ᵥ x = 0 := hpsd.dotProduct_mulVec_zero_iff.mp (by simpa using h0.symm)
  obtain ⟨c, hc⟩ := hspan ⟨x, by simpa [LinearMap.mem_ker] using hMx⟩
  have hcx : c • w = x := congrArg Subtype.val hc
  have hci : c * w i = 0 := by
    have h := congrFun hcx i
    rw [hxi] at h
    simpa using h
  have hc0 : c = 0 := (mul_eq_zero.mp hci).resolve_right hi
  rw [← hcx, hc0, zero_smul]

/-- If `M` is positive on the hyperplane `x i = 0`, then the principal cofactor `adjugate M i i`
is not zero. -/
lemma adjugate_diag_ne_zero {M : Matrix (Fin 4) (Fin 4) ℝ} {i : Fin 4}
    (hpos : PosOnHyperplane M i) : M.adjugate i i ≠ 0 := by
  rw [Matrix.adjugate_apply]
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow (j : Fin 4) : M.updateRow i (Pi.single i 1) j ⬝ᵥ x = 0 := congrFun hx j
  have hxi : x i = 0 := by
    have h := hrow i
    rwa [Matrix.updateRow_self, single_dotProduct, one_mul] at h
  have hMx (j : Fin 4) (hj : j ≠ i) : (M *ᵥ x) j = 0 := by
    have h := hrow j
    rwa [Matrix.updateRow_ne hj] at h
  have hzero : x ⬝ᵥ M *ᵥ x = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · rw [hj, hxi, zero_mul]
    · rw [hMx j hj, mul_zero]
  exact (hpos x hxi hx0).ne' hzero

/-- The principal cofactors of a positive semidefinite matrix are nonnegative. -/
lemma adjugate_diag_nonneg {M : Matrix (Fin 4) (Fin 4) ℝ} (hpsd : M.PosSemidef) (i : Fin 4) :
    0 ≤ M.adjugate i i := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Even.neg_one_pow ⟨(i : ℕ), rfl⟩, one_mul]
  exact (hpsd.submatrix _).det_nonneg

/-- A symmetric matrix that is positive on a coordinate hyperplane and has determinant zero is
positive semidefinite of rank three. -/
lemma posSemidef_and_rank_eq_three_of_det_eq_zero {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : M.IsHermitian) {i : Fin 4} (hpos : PosOnHyperplane M i) (hdet : M.det = 0) :
    M.PosSemidef ∧ M.rank = 3 := by
  obtain ⟨u, hu0, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hui : u i ≠ 0 := by
    intro h
    have hlt := hpos u h hu0
    rw [hMu, dotProduct_zero] at hlt
    exact lt_irrefl _ hlt
  -- every vector is a vector of the hyperplane plus a multiple of `u`
  have hsplit (x : Fin 4 → ℝ) : ∃ c : ℝ, ∃ y : Fin 4 → ℝ, y i = 0 ∧ x = y + c • u := by
    refine ⟨x i / u i, x - (x i / u i) • u, ?_, (sub_add_cancel _ _).symm⟩
    simp [div_mul_cancel₀ _ hui]
  have hmul (y : Fin 4 → ℝ) (c : ℝ) : M *ᵥ (y + c • u) = M *ᵥ y := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMu, smul_zero, add_zero]
  have hform (y : Fin 4 → ℝ) (c : ℝ) :
      (y + c • u) ⬝ᵥ M *ᵥ (y + c • u) = y ⬝ᵥ M *ᵥ y := by
    have hcross : u ⬝ᵥ M *ᵥ y = 0 := by
      have h := hsymm.star_dotProduct_mulVec_comm u y
      simp only [star_trivial] at h
      rw [h, hMu, dotProduct_zero]
    rw [hmul, add_dotProduct, smul_dotProduct, hcross, smul_zero, add_zero]
  have hzero (y : Fin 4 → ℝ) (hyi : y i = 0) (hMy : M *ᵥ y = 0) : y = 0 := by
    by_contra hy
    have hlt := hpos y hyi hy
    rw [hMy, dotProduct_zero] at hlt
    exact lt_irrefl _ hlt
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x => ?_
    obtain ⟨c, y, hyi, rfl⟩ := hsplit x
    rw [star_trivial, hform]
    by_cases hy : y = 0
    · rw [hy, zero_dotProduct]
    · exact (hpos y hyi hy).le
  · have hu_mem : u ∈ LinearMap.ker M.mulVecLin := by simpa [LinearMap.mem_ker] using hMu
    have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
      refine (finrank_eq_one_iff_of_nonzero' (⟨u, hu_mem⟩ : LinearMap.ker M.mulVecLin)
        (fun h => hu0 (congrArg Subtype.val h))).mpr ?_
      rintro ⟨x, hx⟩
      have hMx : M *ᵥ x = 0 := by simpa [LinearMap.mem_ker] using hx
      obtain ⟨c, y, hyi, rfl⟩ := hsplit x
      rw [hmul] at hMx
      refine ⟨c, Subtype.ext ?_⟩
      simp [hzero y hyi hMx]
    have h := finrank_ker_add_rank M
    omega

/-! ### The matrices `corrOfVec z` -/

lemma corrOfVec_isHermitian (z : Fin 6 → ℝ) : (corrOfVec z).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [corrOfVec]

lemma continuous_corrOfVec : Continuous corrOfVec :=
  continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun z =>
    (N4RankStart.corrOfVec_entry_analyticAt i j z).continuousAt

/-- Positivity on a coordinate hyperplane persists in a neighbourhood: the unit sphere of the
hyperplane is compact. -/
lemma eventually_posOnHyperplane {v : Fin 6 → ℝ} {i : Fin 4}
    (hpos : PosOnHyperplane (corrOfVec v) i) :
    ∀ᶠ z in nhds v, PosOnHyperplane (corrOfVec z) i := by
  have hK : IsCompact ({x : Fin 4 → ℝ | x i = 0} ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left (isClosed_eq (continuous_apply i) continuous_const)
  have hcont : Continuous fun p : (Fin 6 → ℝ) × (Fin 4 → ℝ) => p.2 ⬝ᵥ corrOfVec p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct
      ((continuous_corrOfVec.comp continuous_fst).matrix_mulVec continuous_snd)
  have hev : ∀ᶠ z in nhds v, ∀ x ∈ {x : Fin 4 → ℝ | x i = 0} ∩ Metric.sphere 0 1,
      0 < x ⬝ᵥ corrOfVec z *ᵥ x := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hx0 : x ≠ 0 := by
      rintro rfl
      simpa using hx.2
    exact hcont.continuousAt.eventually (lt_mem_nhds (hpos x hx.1 hx0))
  filter_upwards [hev] with z hz x hxi hx0
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hn
  have h := hz (‖x‖⁻¹ • x) ⟨by simp [hxi], by simp [norm_smul, hn.ne']⟩
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  exact (mul_pos_iff_of_pos_left hinv).mp ((mul_pos_iff_of_pos_left hinv).mp h)

/-- The determinant of `corrOfVec z` as a polynomial in the six coordinates. -/
lemma det_corrOfVec_eq (z : Fin 6 → ℝ) :
    (corrOfVec z).det =
      1 - (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2)
        + 2 * (z 0 * z 1 * z 3 + z 0 * z 2 * z 4 + z 1 * z 2 * z 5 + z 3 * z 4 * z 5)
        + (z 0 ^ 2 * z 5 ^ 2 + z 1 ^ 2 * z 4 ^ 2 + z 2 ^ 2 * z 3 ^ 2
          - 2 * (z 0 * z 1 * z 4 * z 5 + z 0 * z 2 * z 3 * z 5 + z 1 * z 2 * z 3 * z 4)) := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    corrOfVec, Fin.succAbove]
  ring

/-- The sum of the four principal cofactors of `corrOfVec z` as a polynomial in the six
coordinates. -/
lemma sum_adjugate_diag_corrOfVec_eq (z : Fin 6 → ℝ) :
    ∑ i, (corrOfVec z).adjugate i i =
      4 - 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2)
        + 2 * (z 0 * z 1 * z 3 + z 0 * z 2 * z 4 + z 1 * z 2 * z 5 + z 3 * z 4 * z 5) := by
  simp only [Fin.sum_univ_four, Matrix.adjugate_fin_succ_eq_det_submatrix]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, corrOfVec, Fin.succAbove]
  ring

/-- Along the ray `s ↦ s • v` the determinant has derivative `4 det - (sum of the principal
cofactors)` at `s = 1`. -/
lemma hasDerivAt_det_corrOfVec_smul (v : Fin 6 → ℝ) :
    HasDerivAt (fun s : ℝ => (corrOfVec (s • v)).det)
      (4 * (corrOfVec v).det - ∑ i, (corrOfVec v).adjugate i i) 1 := by
  have h := (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_pow 2 (1 : ℝ)).mul_const
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2))).add
    ((hasDerivAt_pow 3 (1 : ℝ)).mul_const
      (2 * (v 0 * v 1 * v 3 + v 0 * v 2 * v 4 + v 1 * v 2 * v 5 + v 3 * v 4 * v 5)))).add
    ((hasDerivAt_pow 4 (1 : ℝ)).mul_const
      (v 0 ^ 2 * v 5 ^ 2 + v 1 ^ 2 * v 4 ^ 2 + v 2 ^ 2 * v 3 ^ 2
          - 2 * (v 0 * v 1 * v 4 * v 5 + v 0 * v 2 * v 3 * v 5 + v 1 * v 2 * v 3 * v 4)))
  convert h using 1
  · funext s
    simp only [det_corrOfVec_eq, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
    ring
  · rw [det_corrOfVec_eq, sum_adjugate_diag_corrOfVec_eq]
    norm_num
    ring

/-- Part (1): at a positive semidefinite point of rank three the derivative of the determinant
in the direction `v` is minus the sum of the principal cofactors, which is negative. -/
lemma fderiv_det_corrOfVec_ne_zero (v : Fin 6 → ℝ) (hpsd : (corrOfVec v).PosSemidef)
    (hrank : (corrOfVec v).rank = 3) :
    fderiv ℝ (fun z : Fin 6 → ℝ => (corrOfVec z).det) v ≠ 0 := by
  intro h0
  have hdet : (corrOfVec v).det = 0 := det_eq_zero_of_rank_eq_three hrank
  obtain ⟨i, hi⟩ := exists_posOnHyperplane hpsd hrank
  have hF : HasFDerivAt (fun z : Fin 6 → ℝ => (corrOfVec z).det)
      (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) ((1 : ℝ) • v) := by
    rw [one_smul, ← h0]
    exact (N4RankStart.corrOfVec_det_analytic v (Set.mem_univ v)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => s • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hcomp := hF.comp_hasDerivAt (1 : ℝ) hline
  have huniq := hcomp.unique (hasDerivAt_det_corrOfVec_smul v)
  have hsum : 0 < ∑ j, (corrOfVec v).adjugate j j :=
    Finset.sum_pos' (fun j _ => adjugate_diag_nonneg hpsd j)
      ⟨i, Finset.mem_univ i,
        lt_of_le_of_ne (adjugate_diag_nonneg hpsd i) (adjugate_diag_ne_zero hi).symm⟩
  rw [hdet] at huniq
  simp only [_root_.zero_apply, mul_zero, zero_sub] at huniq
  linarith
/-- See the module docstring. -/
theorem rank_three_regular_level_set (v : Fin 6 → ℝ)
    (hpsd : (GC4.corrOfVec v).PosSemidef) (hrank : (GC4.corrOfVec v).rank = 3) :
    fderiv ℝ (fun z : Fin 6 → ℝ => (GC4.corrOfVec z).det) v ≠ 0 ∧
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ v ∈ U ∧
      ∀ z ∈ U, ((GC4.corrOfVec z).PosSemidef ∧ (GC4.corrOfVec z).rank = 3) ↔
        (GC4.corrOfVec z).det = 0 := by
  refine ⟨fderiv_det_corrOfVec_ne_zero v hpsd hrank, ?_⟩
  obtain ⟨i, hi⟩ := exists_posOnHyperplane hpsd hrank
  obtain ⟨U, hU, hUopen, hvU⟩ := eventually_nhds_iff.mp (eventually_posOnHyperplane hi)
  exact ⟨U, hUopen, hvU, fun z hz => ⟨fun h => det_eq_zero_of_rank_eq_three h.2, fun h =>
    posSemidef_and_rank_eq_three_of_det_eq_zero (corrOfVec_isHermitian z) (hU z hz) h⟩⟩

end FixedPoints.Helpers.N4Stratum
