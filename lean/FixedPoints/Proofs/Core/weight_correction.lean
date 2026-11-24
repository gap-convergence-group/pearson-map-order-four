import FixedPoints.Defs
import FixedPoints.Cards.posEq_existsUnique
open Matrix
open FixedPoints.Core
namespace FixedPoints.Proofs.Core.weight_correction

lemma symm_dot {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (x y : Fin m → ℝ) : x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← vecMul_transpose]
  have h : Aᵀ = A := by simpa using hA.eq
  rw [h]

lemma spectral_lower {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (c : ℝ) (hc : ∀ j, c ≤ hA.eigenvalues j) : (A - c • 1).PosSemidef := by
  let U := hA.eigenvectorUnitary
  have hp : (diagonal (fun j => hA.eigenvalues j - c)).PosSemidef :=
    .diagonal (fun j => sub_nonneg.mpr (hc j))
  have hid : A - c • 1 =
      U.val * diagonal (fun j => hA.eigenvalues j - c) * U.valᴴ := by
    have hh := hA.spectral_theorem
    simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] at hh
    conv_lhs => lhs; rw [hh]
    change (Unitary.conjStarAlgAut ℝ _ U) (diagonal hA.eigenvalues) - c • 1 = _
    rw [← map_one (Unitary.conjStarAlgAut ℝ _ U), ← map_smul, ← map_sub]
    rw [Unitary.conjStarAlgAut_apply]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hid]
  exact hp.mul_mul_conjTranspose_same _

lemma square_comparison {m : ℕ} {G D : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (hD : D.IsHermitian)
    (hH : (G * G - D * G * D).PosSemidef) : (G - D * D).PosSemidef := by
  let F := G - D * D
  have hF : F.IsHermitian := by
    change (G - D * D)ᴴ = G - D * D
    rw [conjTranspose_sub, conjTranspose_mul, hG.isHermitian.eq, hD.eq]
  apply hF.posSemidef_iff_eigenvalues_nonneg.mpr
  intro j
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ hF.eigenvalues
    ⟨j, Finset.mem_univ _⟩
  let c := hF.eigenvalues k
  have hc : ∀ a, c ≤ hF.eigenvalues a := fun a => hk a (Finset.mem_univ _)
  suffices 0 ≤ c from le_trans this (hc j)
  by_contra hn
  have hn : c < 0 := lt_of_not_ge hn
  let x : Fin m → ℝ := hF.eigenvectorBasis k
  have hx : x ≠ 0 := by
    intro h
    have hz : hF.eigenvectorBasis k = 0 := by ext a; exact congrFun h a
    exact hF.eigenvectorBasis.toBasis.ne_zero k hz
  have he : F *ᵥ x = c • x := hF.mulVec_eigenvectorBasis k
  have hlow := (spectral_lower hF c hc).dotProduct_mulVec_nonneg (D *ᵥ x)
  have hpos := hG.dotProduct_mulVec_pos hx
  have hnon := hH.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at hlow hpos hnon
  have hid : G * G - D * G * D = F * G + D * D * F - D * F * D := by
    dsimp [F]
    noncomm_ring
  rw [hid, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
    ← mulVec_mulVec, symm_dot hF, he, smul_dotProduct,
    ← mulVec_mulVec x (D * D) F, he, mulVec_smul, dotProduct_smul,
    ← mulVec_mulVec x D D, symm_dot hD x (D *ᵥ x),
    ← mulVec_mulVec x (D * F) D, ← mulVec_mulVec (D *ᵥ x) D F, symm_dot hD x (F *ᵥ (D *ᵥ x))] at hnon
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul] at hlow
  simp only [smul_eq_mul] at hlow hnon
  have hh : c * (x ⬝ᵥ G *ᵥ x) < 0 := mul_neg_of_neg_of_pos hn hpos
  linarith
lemma kernel_pos {m : ℕ} (p : ℕ) (t : Fin m → ℝ)
    (ht : ∀ a, 0 < t a) (hs : (∑ a, t a) < (p : ℝ)) : (K0 p t).PosDef := by
  have hp : (0 : ℝ) < p := lt_of_le_of_lt (Finset.sum_nonneg fun a _ => (ht a).le) hs
  have hv : (vecMulVec (q t) (q t)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (q t)
  apply PosDef.of_dotProduct_mulVec_pos
  · exact isHermitian_one.sub ((hv.smul (by positivity : 0 ≤ (1 : ℝ) / p)).isHermitian)
  intro x hx
  have hxpos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff.mpr hx)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (q t) x
  have hq : ∑ a, q t a ^ 2 = ∑ a, t a := by
    apply Finset.sum_congr rfl
    intro a _
    exact Real.sq_sqrt (ht a).le
  rw [hq] at hcs
  have hxx : ∑ a, x a ^ 2 = x ⬝ᵥ x := by simp [dotProduct, pow_two]
  rw [hxx] at hcs
  have hmul : (q t ⬝ᵥ x) ^ 2 < (p : ℝ) * (x ⬝ᵥ x) :=
    lt_of_le_of_lt hcs (mul_lt_mul_of_pos_right hs hxpos)
  have heq : x ⬝ᵥ ((K0 p t) *ᵥ x) = x ⬝ᵥ x - (q t ⬝ᵥ x) ^ 2 / p := by
    simp only [K0, K, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
      dotProduct_sub, dotProduct_smul, op_smul_eq_smul]
    rw [dotProduct_comm x (q t)]
    simp [smul_eq_mul]
    ring
  simp only [star_trivial]
  rw [heq]
  exact sub_pos.mpr ((div_lt_iff₀ hp).mpr (by nlinarith [hmul]))

lemma diagonal_strict {m : ℕ} {K G : Matrix (Fin m) (Fin m) ℝ}
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) (hG : G.PosDef)
    (hK : (1 - K).PosSemidef)
    (heq : G * K * G = diagonal d * G * diagonal d)
    (i : Fin m) (hKi : K i i < 1) : d i ^ 2 < G i i := by
  let D := diagonal d
  have hD : D.IsHermitian := isHermitian_diagonal d
  have hH : (G * G - D * G * D).PosSemidef := by
    have hh := hK.mul_mul_conjTranspose_same G
    rw [hG.isHermitian.eq] at hh
    convert hh using 1
    dsimp [D]
    rw [mul_sub, mul_one, sub_mul, heq]
  have hF := square_comparison hG hD hH
  have hnon : 0 ≤ G i i - d i ^ 2 := by
    simpa [D, diagonal_mul_diagonal, pow_two] using hF.diag_nonneg (i := i)
  by_contra hn
  have hii : G i i = d i ^ 2 := by linarith
  let e : Fin m → ℝ := Pi.single i 1
  have hzero : (G - D * D) *ᵥ e = 0 := by
    apply (hF.dotProduct_mulVec_zero_iff (x := e)).mp
    simp [e, D, hii, diagonal_mul_diagonal, pow_two]
  have hde : D *ᵥ e = d i • e := by
    ext j
    by_cases hj : j = i <;> simp [D, e, hj]
  have hge : G *ᵥ e = d i ^ 2 • e := by
    rw [sub_mulVec, sub_eq_zero, ← mulVec_mulVec, hde, mulVec_smul, hde] at hzero
    simpa [smul_smul, pow_two] using hzero
  have hh := congrArg (fun M => e ⬝ᵥ (M *ᵥ e)) heq
  change e ⬝ᵥ ((G * K * G) *ᵥ e) = e ⬝ᵥ ((D * G * D) *ᵥ e) at hh
  simp only [← mulVec_mulVec] at hh
  rw [symm_dot hG.isHermitian e, symm_dot hD e, hge, hde,
    mulVec_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul] at hh
  simp only [e, single_dotProduct, one_mul, mulVec_single_one, col_apply,
    smul_eq_mul] at hh
  have hd2 : 0 < d i ^ 2 := sq_pos_of_pos (hd i)
  rw [hii] at hh
  nlinarith [mul_lt_mul_of_pos_left hKi (mul_pos hd2 hd2)]

lemma exact_deficit {m : ℕ} {K G : Matrix (Fin m) (Fin m) ℝ}
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) (hG : G.PosDef)
    (heq : G * K * G = diagonal d * G * diagonal d) (i : Fin m) :
    let z := ((d i) • (diagonal d)⁻¹ - 1) *ᵥ G.col i
    z ⬝ᵥ (G⁻¹ *ᵥ z) = d i ^ 2 * K⁻¹ i i - G i i := by
  let D := diagonal d
  have hD : D.PosDef := PosDef.diagonal hd
  have hgdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have hddet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD.isUnit
  have hinv := congrArg (fun M => M⁻¹) heq
  change (G * K * G)⁻¹ = (D * G * D)⁻¹ at hinv
  simp only [Matrix.mul_inv_rev] at hinv
  have hki : K⁻¹ = G * D⁻¹ * G⁻¹ * D⁻¹ * G := by
    have hh := congrArg (fun M => G * M * G) hinv
    simpa only [mul_assoc, mul_nonsing_inv_cancel_left G _ hgdet,
      nonsing_inv_mul G hgdet, mul_one] using hh
  let e : Fin m → ℝ := Pi.single i 1
  let v := G *ᵥ e
  let w := D⁻¹ *ᵥ v
  have hv : G⁻¹ *ᵥ v = e := by
    dsimp [v]
    rw [mulVec_mulVec, nonsing_inv_mul G hgdet, one_mulVec]
  have hw : d i * w i = G i i := by
    have hh : D *ᵥ w = v := by
      dsimp [w]
      rw [mulVec_mulVec, mul_nonsing_inv D hddet, one_mulVec]
    have hi := congrFun hh i
    simpa [D, v, e, mulVec_diagonal] using hi
  have hκ : w ⬝ᵥ (G⁻¹ *ᵥ w) = K⁻¹ i i := by
    have hh := congrArg (fun M => e ⬝ᵥ (M *ᵥ e)) hki
    simp only [← mulVec_mulVec] at hh
    rw [symm_dot hG.isHermitian e,
      symm_dot hD.inv.isHermitian (G *ᵥ e)] at hh
    change e ⬝ᵥ (K⁻¹ *ᵥ e) = w ⬝ᵥ (G⁻¹ *ᵥ w) at hh
    simpa only [e, mulVec_single_one, single_dotProduct, one_mul, col_apply] using hh.symm
  have hvv : v ⬝ᵥ (G⁻¹ *ᵥ v) = G i i := by
    rw [hv]
    simp [v, e]
  have hwv : d i * (w ⬝ᵥ (G⁻¹ *ᵥ v)) = G i i := by
    rw [hv]
    simpa [e] using hw
  have hvw : v ⬝ᵥ (G⁻¹ *ᵥ w) = w ⬝ᵥ (G⁻¹ *ᵥ v) := by
    rw [symm_dot hG.inv.isHermitian, dotProduct_comm]
  change (((d i) • D⁻¹ - 1) *ᵥ G.col i) ⬝ᵥ
    (G⁻¹ *ᵥ (((d i) • D⁻¹ - 1) *ᵥ G.col i)) = _
  have hcol : G.col i = v := by simp [v, e]
  rw [hcol]
  simp only [sub_mulVec, smul_mulVec, one_mulVec]
  change (d i • w - v) ⬝ᵥ (G⁻¹ *ᵥ (d i • w - v)) = _
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hκ, hvv, hvw]
  nlinarith [hwv]

theorem solution :
    ∀ {m : ℕ} (p : ℕ) (t n r α : Fin m → ℝ),
  (∀ a, 0 < t a) →
  (∑ a, t a) < (p : ℝ) →
  (∀ a, 0 < n a) →
  (∀ a, 1 ≤ r a) →
  Core.Normalized (Core.K0 p t) n r α →
  ∀ i : Fin m,
    α i = n i / (r i - 1 + (Core.K0 p t)⁻¹ i i) +
      dotProduct (Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i)
        ((Core.G (Core.K0 p t) α)⁻¹ *ᵥ
          Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i) /
        (r i - 1 + (Core.K0 p t)⁻¹ i i) ∧
    n i / (r i - 1 + (Core.K0 p t)⁻¹ i i) ≤ α i ∧
    α i < n i / r i := by
  intro m p t n r α ht hs _hn hr hnorm i
  have hα := hnorm.1
  have hd : ∀ a, 0 < Real.sqrt (α a) := fun a => Real.sqrt_pos.mpr (hα a)
  have hK := kernel_pos p t ht hs
  have hE : (Core.E α).PosDef := PosDef.diagonal hd
  have hu := FixedPoints.posEq_existsUnique (Core.K0 p t) (Core.E α) hK hE
  have hG : (Core.G (Core.K0 p t) α).PosDef ∧
      Core.G (Core.K0 p t) α * Core.K0 p t * Core.G (Core.K0 p t) α =
      Core.E α * Core.G (Core.K0 p t) α * Core.E α := by
    simp only [Core.G, dif_pos hu]
    exact Classical.choose_spec hu.exists
  have hp : (0 : ℝ) < p :=
    lt_of_le_of_lt (Finset.sum_nonneg fun a _ => (ht a).le) hs
  have hgap : (1 - Core.K0 p t).PosSemidef := by
    have hv : (vecMulVec (Core.q t) (Core.q t)).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (Core.q t)
    simpa only [Core.K0, Core.K, sub_sub_cancel] using
      hv.smul (by positivity : 0 ≤ (1 : ℝ) / p)
  have hKi : Core.K0 p t i i < 1 := by
    simp only [Core.K0, Core.K, Matrix.sub_apply, one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, Core.q]
    exact sub_lt_self _ (mul_pos (one_div_pos.mpr hp)
      (mul_pos (Real.sqrt_pos.mpr (ht i)) (Real.sqrt_pos.mpr (ht i))))
  have hstrict : α i < Core.G (Core.K0 p t) α i i := by
    simpa only [Real.sq_sqrt (hα i).le] using
      diagonal_strict (fun a => Real.sqrt (α a)) hd hG.1 hgap hG.2 i hKi
  have hsq : (fun a => Real.sqrt (α a) ^ 2) = α :=
    funext fun a => Real.sq_sqrt (hα a).le
  have heta : Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i =
      ((Real.sqrt (α i)) • (diagonal (fun a => Real.sqrt (α a)))⁻¹ - 1) *ᵥ
        (Core.G (Core.K0 p t) α).col i := by
    unfold Core.eta
    rw [hsq]
  have hdef := exact_deficit (fun a => Real.sqrt (α a)) hd hG.1 hG.2 i
  dsimp only at hdef
  rw [← heta, Real.sq_sqrt (hα i).le] at hdef
  have hc : 0 < r i - 1 + (Core.K0 p t)⁻¹ i i := by
    have hkpos := hK.inv.diag_pos (i := i)
    linarith [hr i]
  have hcne := ne_of_gt hc
  have hcorr : α i = n i / (r i - 1 + (Core.K0 p t)⁻¹ i i) +
      (Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i) ⬝ᵥ
        ((Core.G (Core.K0 p t) α)⁻¹ *ᵥ
          Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i) /
        (r i - 1 + (Core.K0 p t)⁻¹ i i) := by
    rw [← add_div]
    apply (eq_div_iff hcne).mpr
    nlinarith [hnorm.2 i]
  refine ⟨hcorr, ?_, ?_⟩
  · have hnon := hG.1.inv.posSemidef.dotProduct_mulVec_nonneg
      (Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i)
    simp only [star_trivial] at hnon
    rw [hcorr]
    exact le_add_of_nonneg_right (div_nonneg hnon hc.le)
  · apply (lt_div_iff₀ (by linarith [hr i] : 0 < r i)).mpr
    nlinarith [hnorm.2 i]

end FixedPoints.Proofs.Core.weight_correction
