import FixedPoints.Defs
import FixedPoints.Cards.Core.G_loewner_bounds
import FixedPoints.Cards.Core.deficit_formula
open scoped Matrix.Norms.Elementwise
open FixedPoints.Core
namespace FixedPoints.Proofs.Core.G_analytic

open Matrix Filter Topology
open scoped MatrixOrder
set_option maxHeartbeats 1600000

abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev Sym (m : ℕ) := selfAdjoint (Mat m)

noncomputable local instance symFinite (m : ℕ) : FiniteDimensional ℝ (Sym m) :=
  inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Mat m)))

lemma posDef_near {m : ℕ} (A : Sym m) (hA : (A : Mat m).PosDef) :
    ∀ᶠ B : Sym m in 𝓝 A, (B : Mat m).PosDef := by
  have hu : ∀ᶠ B : Sym m in 𝓝 A,
      ∀ v ∈ Metric.sphere (0 : Fin m → ℝ) 1, 0 < v ⬝ᵥ ((B : Mat m) *ᵥ v) := by
    apply (isCompact_sphere (0 : Fin m → ℝ) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hvn : v ≠ 0 := by
      intro he
      simp [he] at hv
    have hc : Continuous (fun z : Sym m × (Fin m → ℝ) =>
        z.2 ⬝ᵥ ((z.1 : Mat m) *ᵥ z.2)) := by
      have hcM : Continuous (fun z : Sym m × (Fin m → ℝ) => (z.1 : Mat m)) :=
        continuous_subtype_val.comp continuous_fst
      exact continuous_snd.dotProduct (hcM.matrix_mulVec continuous_snd)
    exact hc.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
      change 0 < v ⬝ᵥ ((A : Mat m) *ᵥ v)
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hvn))
  filter_upwards [hu] with B hB
  apply Matrix.PosDef.of_dotProduct_mulVec_pos B.property
  intro v hv
  have ht := hB (‖v‖⁻¹ • v) (by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv)
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at ht
  simp only [star_trivial]
  have hn : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  exact (mul_pos_iff_of_pos_left hn).mp ((mul_pos_iff_of_pos_left hn).mp ht)

lemma kernel_zero {m : ℕ} [NeZero m] (K D X Z : Mat m)
    (hK : K.PosDef) (hD : D.PosDef) (hX : X.PosDef) (hZ : Z.IsHermitian)
    (heq : X * K * X = D * X * D)
    (hlin : Z * K * X + X * K * Z - D * Z * D = 0) : Z = 0 := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, (X + t • Z).PosDef := by
    let f : ℝ → Sym m := fun t => ⟨X + t • Z,
      hX.isHermitian.add (by
        change star (t • Z) = t • Z
        rw [star_smul, star_trivial, show star Z = Z from hZ])⟩
    have hc : Continuous f := by
      apply Continuous.subtype_mk
      fun_prop
    have hh := hc.continuousAt.tendsto.eventually
      (posDef_near (f 0) (by simpa [f] using hX))
    exact hh
  have nonneg (W : Mat m) (hW : W.IsHermitian)
      (hL : W * K * X + X * K * W - D * W * D = 0)
      (hnear : ∀ᶠ t : ℝ in 𝓝 0, (X + t • W).PosDef) : 0 ≤ W := by
    have hp : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hpos⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and hp).exists
    have hid : (X + t • W) * K * (X + t • W) - D * (X + t • W) * D =
        (t * t) • (W * K * W) := by
      calc
        _ = (X * K * X - D * X * D) +
            t • (W * K * X + X * K * W - D * W * D) +
            (t * t) • (W * K * W) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            smul_sub, smul_add]
          module
        _ = _ := by rw [heq, sub_self, hL, smul_zero, zero_add, zero_add]
    have hsup : D * (X + t • W) * D ≤ (X + t • W) * K * (X + t • W) := by
      rw [← sub_nonneg, hid]
      have hp := hK.posSemidef.mul_mul_conjTranspose_same W
      rw [hW.eq] at hp
      exact smul_nonneg (mul_self_nonneg t) hp.nonneg
    have hc := FixedPoints.Proofs.Core.G_loewner_bounds.riccati_compare
      K D X (X + t • W) hK hD hX ht heq.le hsup
    have hc' : 0 ≤ t • W := by simpa only [le_add_iff_nonneg_right] using hc
    have hh := smul_nonneg (inv_nonneg.mpr hpos.le) hc'
    simpa only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] using hh
  have hn := nonneg Z hZ hlin near
  have hm := nonneg (-Z) hZ.neg (by
    calc
      _ = -(Z * K * X + X * K * Z - D * Z * D) := by
        simp only [neg_mul, mul_neg]
        abel
      _ = 0 := by rw [hlin, neg_zero]) (by
      have hc : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
      simpa only [neg_smul, smul_neg] using hc.eventually near)
  exact le_antisymm (neg_nonneg.mp hm) hn


noncomputable local instance symComplete (m : ℕ) : CompleteSpace (Sym m) := by
  set_option backward.isDefEq.respectTransparency false in
    exact FiniteDimensional.complete ℝ (Sym m)

abbrev Param (m : ℕ) := Sym m × (Fin m → ℝ)
abbrev V (m : ℕ) := Param m × Sym m

noncomputable def inc {m : ℕ} : Sym m →L[ℝ] Mat m :=
  (selfAdjoint.submodule ℝ (Mat m)).subtypeL
set_option backward.isDefEq.respectTransparency false in
noncomputable def sym {m : ℕ} : Mat m →L[ℝ] Sym m :=
  (selfAdjointPart ℝ).toContinuousLinearMap
noncomputable def mb {m : ℕ} : Mat m →L[ℝ] Mat m →L[ℝ] Mat m :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (Mat m))).toContinuousLinearMap
lemma mb_apply {m : ℕ} (A B : Mat m) : mb A B = A * B := rfl
lemma inc_apply {m : ℕ} (A : Sym m) : inc A = (A : Mat m) := rfl
lemma sym_apply {m : ℕ} (A : Mat m) (hA : A.IsHermitian) : (sym A : Mat m) = A :=
  (show IsSelfAdjoint A from hA).coe_selfAdjointPart_apply ℝ
noncomputable def kp {m : ℕ} : V m →L[ℝ] Mat m :=
  inc.comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
noncomputable def dp {m : ℕ} : V m →L[ℝ] Mat m :=
  (Matrix.diagonalLinearMap (Fin m) ℝ ℝ).toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
noncomputable def xp {m : ℕ} : V m →L[ℝ] Mat m :=
  inc.comp (ContinuousLinearMap.snd ℝ _ _)
noncomputable def raw {m : ℕ} (x : V m) : Mat m :=
  xp x * kp x * xp x - dp x * xp x * dp x
noncomputable def F {m : ℕ} (x : V m) : V m := (x.1, sym (raw x))
set_option backward.isDefEq.respectTransparency false in
noncomputable def dm {m : ℕ} (A B : Mat m) (a b : V m →L[ℝ] Mat m) :
    V m →L[ℝ] Mat m := (mb A).comp b + (mb.flip B).comp a
attribute [local simp] mb_apply inc_apply

lemma dm_apply {m : ℕ} (A B : Mat m) (a b : V m →L[ℝ] Mat m) (v : V m) :
    dm A B a b v = A * b v + a v * B := rfl
lemma deriv_mul {m : ℕ} {f g : V m → Mat m} {a b : V m →L[ℝ] Mat m} {x : V m}
    (hf : HasFDerivAt f a x) (hg : HasFDerivAt g b x) :
    HasFDerivAt (fun y => f y * g y) (dm (f x) (g x) a b) x := by
  set_option backward.isDefEq.respectTransparency false in
    convert ((mb.hasFDerivAt.comp x hf).clm_apply hg) using 1 <;> rfl
noncomputable def lr {m : ℕ} (x : V m) : V m →L[ℝ] Mat m :=
  dm (xp x * kp x) (xp x) (dm (xp x) (kp x) xp kp) xp -
    dm (dp x * xp x) (dp x) (dm (dp x) (xp x) dp xp) dp
noncomputable def L {m : ℕ} (x : V m) : V m →L[ℝ] V m :=
  (ContinuousLinearMap.fst ℝ _ _).prod (sym.comp (lr x))
lemma analytic_F {m : ℕ} (x : V m) : AnalyticAt ℝ F x := by
  have hm {f g : V m → Mat m} (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) (hg : ContDiff ℝ (⊤ : WithTop ℕ∞) g) :
      ContDiff ℝ (⊤ : WithTop ℕ∞) (fun y => f y * g y) := by
    set_option backward.isDefEq.respectTransparency false in
      exact ((mb (m := m)).contDiff.comp hf).clm_apply hg
  have hr : ContDiff ℝ (⊤ : WithTop ℕ∞) raw :=
    (hm (hm (xp (m := m)).contDiff (kp (m := m)).contDiff) (xp (m := m)).contDiff).sub
      (hm (hm (dp (m := m)).contDiff (xp (m := m)).contDiff) (dp (m := m)).contDiff)
  exact ((ContinuousLinearMap.fst ℝ (Param m) (Sym m)).contDiff.prodMk
    (sym.contDiff.comp hr)).contDiffAt.analyticAt
lemma derivative_F {m : ℕ} (x : V m) : HasFDerivAt F (L x) x := by
  have hr : HasFDerivAt raw (lr x) x :=
    (deriv_mul (deriv_mul (xp (m := m)).hasFDerivAt (kp (m := m)).hasFDerivAt) (xp (m := m)).hasFDerivAt).sub
      (deriv_mul (deriv_mul (dp (m := m)).hasFDerivAt (xp (m := m)).hasFDerivAt) (dp (m := m)).hasFDerivAt)
  exact (ContinuousLinearMap.fst ℝ (Param m) (Sym m)).hasFDerivAt.prodMk
    (sym.hasFDerivAt.comp x hr)
lemma raw_hermitian {m : ℕ} (x : V m) : (raw x).IsHermitian := by
  unfold raw
  change (xp x * kp x * xp x - dp x * xp x * dp x)ᴴ = _
  have hk : (kp x)ᴴ = kp x := x.1.1.property
  have hx : (xp x)ᴴ = xp x := x.2.property
  have hd : (dp x)ᴴ = dp x := isHermitian_diagonal x.1.2
  simp only [conjTranspose_sub, conjTranspose_mul, hk, hx, hd, mul_assoc]
lemma F_formula {m : ℕ} (x : V m) :
    (F x).1 = x.1 ∧ ((F x).2 : Mat m) =
      (x.2 : Mat m) * (x.1.1 : Mat m) * (x.2 : Mat m) -
        diagonal x.1.2 * (x.2 : Mat m) * diagonal x.1.2 :=
  ⟨rfl, sym_apply (raw x) (raw_hermitian x)⟩

attribute [local simp] dm_apply


lemma L_injective {m : ℕ} [NeZero m] (x : V m)
    (hK : (x.1.1 : Mat m).PosDef) (hd : ∀ i, 0 < x.1.2 i)
    (hX : (x.2 : Mat m).PosDef) (heq : raw x = 0) : Function.Injective (L x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv₁ : v.1 = 0 := congrArg Prod.fst hv
  have hrl : lr x v = (v.2 : Mat m) * (x.1.1 : Mat m) * (x.2 : Mat m) +
      (x.2 : Mat m) * (x.1.1 : Mat m) * (v.2 : Mat m) -
      diagonal x.1.2 * (v.2 : Mat m) * diagonal x.1.2 := by
    simp only [lr, ContinuousLinearMap.sub_apply, dm_apply]
    change (x.2 : Mat m) * (x.1.1 : Mat m) * (v.2 : Mat m) +
      ((x.2 : Mat m) * (v.1.1 : Mat m) + (v.2 : Mat m) * (x.1.1 : Mat m)) * (x.2 : Mat m) -
      (diagonal x.1.2 * (x.2 : Mat m) * diagonal v.1.2 +
        (diagonal x.1.2 * (v.2 : Mat m) + diagonal v.1.2 * (x.2 : Mat m)) * diagonal x.1.2) = _
    rw [hv₁]
    simp only [Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, Matrix.diagonal_zero',
      mul_zero, zero_mul, zero_add, add_zero]
    abel
  have hrh : (lr x v).IsHermitian := by
    rw [hrl]
    have hk : (x.1.1 : Mat m)ᴴ = (x.1.1 : Mat m) := x.1.1.property
    have hx : (x.2 : Mat m)ᴴ = (x.2 : Mat m) := x.2.property
    have hvh : (v.2 : Mat m)ᴴ = (v.2 : Mat m) := v.2.property
    have hd : (diagonal x.1.2)ᴴ = diagonal x.1.2 := isHermitian_diagonal _
    unfold Matrix.IsHermitian
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul, hk, hx, hvh, hd,
      mul_assoc]
    abel
  have hzero : lr x v = 0 := by
    have hh := congrArg (fun w : V m => (w.2 : Mat m)) hv
    change (sym (lr x v) : Mat m) = 0 at hh
    rwa [sym_apply _ hrh] at hh
  have hz := kernel_zero (x.1.1 : Mat m) (diagonal x.1.2) (x.2 : Mat m) (v.2 : Mat m)
    hK (Matrix.PosDef.diagonal hd) hX v.2.property
    (sub_eq_zero.mp heq) (hrl ▸ hzero)
  apply Prod.ext hv₁
  exact Subtype.ext hz


lemma analytic_square {m : ℕ} [NeZero m] (K : Sym m) (d : Fin m → ℝ)
    (hK : (K : Mat m).PosDef) (hd : ∀ i, 0 < d i) :
    AnalyticAt ℝ (fun p : Param m => Core.G (p.1 : Mat m) (fun i => p.2 i ^ 2)) (K, d) := by
  haveI : ContinuousSMul ℝ (Sym m) := by
    set_option backward.isDefEq.respectTransparency false in infer_instance
  let G := Core.G (K : Mat m) (fun i => d i ^ 2)
  have hG := FixedPoints.Proofs.Core.deficit_formula.core_spec (K : Mat m)
    (fun i => d i ^ 2) hK (fun i => sq_pos_of_pos (hd i))
  have hE : Core.E (fun i => d i ^ 2) = diagonal d := by
    simp only [Core.E, Real.sqrt_sq (hd _).le]
  let x : V m := ((K, d), ⟨G, hG.1.isHermitian⟩)
  have hx : raw x = 0 := by
    change G * (K : Mat m) * G - diagonal d * G * diagonal d = 0
    rw [← hE]
    exact sub_eq_zero.mpr hG.2
  have hinj := L_injective x hK hd hG.1 hx
  let e : V m ≃L[ℝ] V m := ContinuousLinearEquiv.ofBijective (L x)
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
  have he : (e : V m →L[ℝ] V m) = L x := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hFd : HasFDerivAt F (e : V m →L[ℝ] V m) x := by
    rw [he]
    exact derivative_F x
  have hFs : HasStrictFDerivAt F (e : V m →L[ℝ] V m) x := by
    rw [← hFd.fderiv]
    exact (analytic_F x).hasStrictFDerivAt
  let H := hFs.toOpenPartialHomeomorph F
  have hH : x ∈ H.source := hFs.mem_toOpenPartialHomeomorph_source
  have hHF : (H : V m → V m) = F := rfl
  let J : Param m →L[ℝ] V m := ContinuousLinearMap.inl ℝ _ _
  have hFx : F x = J (K, d) := by
    change (x.1, sym (raw x)) = ((K, d), 0)
    rw [hx, map_zero]
  let b : Param m → V m := fun p => H.symm (J p)
  have hb₀ : b (K, d) = x := by
    have hh := H.left_inv hH
    rw [hHF, hFx] at hh
    exact hh
  have hHa := H.analyticAt_symm' hH (analytic_F x) hFd.fderiv
  have hb : AnalyticAt ℝ b (K, d) := by
    change AnalyticAt ℝ H.symm (F x) at hHa
    rw [hFx] at hHa
    exact hHa.comp (J.analyticAt _)
  have hright : ∀ᶠ p in 𝓝 (K, d), F (b p) = J p := by
    have hh := H.eventually_right_inverse' hH
    rw [hHF, hFx] at hh
    exact J.continuous.continuousAt.tendsto.eventually hh
  have hbp : ∀ᶠ p in 𝓝 (K, d), ((b p).2 : Mat m).PosDef := by
    have hc := hb.continuousAt.snd
    have hh := hc.tendsto.eventually (posDef_near (b (K, d)).2 (by
      rw [hb₀]
      exact hG.1))
    exact hh
  have hkp : ∀ᶠ p : Param m in 𝓝 (K, d), (p.1 : Mat m).PosDef := by
    have hc : ContinuousAt (fun p : Param m => p.1) (K, d) := continuous_fst.continuousAt
    exact hc.preimage_mem_nhds (posDef_near K hK)
  have hdp : ∀ᶠ p : Param m in 𝓝 (K, d), ∀ i, 0 < p.2 i := by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).comp continuous_snd).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (hd i))
  have hg : AnalyticAt ℝ (fun p => ((b p).2 : Mat m)) (K, d) :=
    ((inc (m := m)).analyticAt _).comp (((ContinuousLinearMap.snd ℝ (Param m) (Sym m)).analyticAt _).comp hb)
  apply hg.congr
  filter_upwards [hright, hbp, hkp, hdp] with p hright hp hkp hdp
  have hfirst : (b p).1 = p := congrArg Prod.fst hright
  have hEq : (b p).2.val * (p.1 : Mat m) * (b p).2.val =
      diagonal p.2 * (b p).2.val * diagonal p.2 := by
    have hh := congrArg (fun w : V m => (w.2 : Mat m)) hright
    change ((F (b p)).2 : Mat m) = 0 at hh
    rw [(F_formula (b p)).2, hfirst] at hh
    exact sub_eq_zero.mp hh
  have hEp : Core.E (fun i => p.2 i ^ 2) = diagonal p.2 := by
    simp only [Core.E, Real.sqrt_sq (hdp _).le]
  have hu := FixedPoints.posEq_existsUnique (p.1 : Mat m)
    (Core.E (fun i => p.2 i ^ 2)) hkp (by rw [hEp]; exact Matrix.PosDef.diagonal hdp)
  apply hu.unique
  · exact ⟨hp, by rw [hEp]; exact hEq⟩
  · exact FixedPoints.Proofs.Core.deficit_formula.core_spec _ _ hkp
      (fun i => sq_pos_of_pos (hdp i))

theorem solution :
    ∀ {m : ℕ} (K : selfAdjoint (Matrix (Fin m) (Fin m) ℝ))
    (α : Fin m → ℝ)
    (hK : (K : Matrix (Fin m) (Fin m) ℝ).PosDef)
    (hα : ∀ a, 0 < α a),
  AnalyticAt ℝ
    (fun x : selfAdjoint (Matrix (Fin m) (Fin m) ℝ) × (Fin m → ℝ) =>
      Core.G (x.1 : Matrix (Fin m) (Fin m) ℝ) x.2)
    (K, α) := by
  intro m K α hK hα
  by_cases hm : m = 0
  · subst m
    have he : (fun x : Sym 0 × (Fin 0 → ℝ) => Core.G (x.1 : Mat 0) x.2) =
        (fun _ => (0 : Mat 0)) := by
      funext x
      exact Subsingleton.elim _ _
    rw [he]
    exact analyticAt_const
  letI : NeZero m := ⟨hm⟩
  let s : Param m → Param m := fun p => (p.1, fun i => Real.sqrt (p.2 i))
  have hs : AnalyticAt ℝ s (K, α) := by
    apply ContDiffAt.analyticAt
    apply ContDiffAt.prodMk contDiffAt_fst
    apply contDiffAt_pi.mpr
    intro i
    have hh := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.contDiffAt).comp
      (K, α) (show ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (fun p : Param m => p.2) (K, α) from contDiffAt_snd)
    exact hh.sqrt (hα i).ne'
  have ha := (analytic_square K (fun i => Real.sqrt (α i)) hK
    (fun i => Real.sqrt_pos.mpr (hα i))).comp_of_eq hs rfl
  apply ha.congr
  have hp : ∀ᶠ p : Param m in 𝓝 (K, α), ∀ i, 0 < p.2 i := by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).comp continuous_snd).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (hα i))
  filter_upwards [hp] with p hp
  change Core.G (p.1 : Mat m) (fun i => Real.sqrt (p.2 i) ^ 2) = Core.G (p.1 : Mat m) p.2
  congr 1
  funext i
  exact Real.sq_sqrt (hp i).le

end FixedPoints.Proofs.Core.G_analytic
