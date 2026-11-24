import Mathlib
import FixedPoints.Cards.GC4.adapted_norms
import FixedPoints.Cards.GC4.center_stable_lipschitz_graph
import FixedPoints.Cards.GC4.cutoff_nonlinear_terms

/-!
# Retained orbits of a normal form lie on a Lipschitz graph

Dynamics for the card `retained_orbits_lipschitz_graph_angular` (72da), manuscript
`global_convergence_n4` L4093–L4188. Let `T (v, y) = (C v + f (v, y), A y + g (v, y))` on `V × Y`
with `ρ(C) ≤ 1`, `ρ(A⁻¹) < 1` (spectral radii of the complexifications), and `f`, `g` of class `C¹`
on a ball of radius `r`, vanishing with their derivatives at `0`. Then there are a radius `ρ ≤ r`
with `T(ball ρ) ⊆ ball r` and a Lipschitz `ψ` with `ψ 0 = 0` such that every `T`-orbit inside
`ball ρ` lies on `y = ψ(v)`.

The manuscript chooses `1 < γ < ρ(A⁻¹)⁻¹`, adapted norms (card `GC4.adapted_norms`), a cutoff of
`f, g` (card `GC4.cutoff_nonlinear_terms`) and the Lyapunov–Perron graph (card
`GC4.center_stable_lipschitz_graph`). To keep the canonical sup norms, the adapted norms are used
here only to bound the powers `‖C^m‖ ≤ K₁ c₁^m` and `‖A^{-m}‖ ≤ K₂ c₂^m`, and the graph is taken
for the `m`-th iterate `T^[m]`, for which `‖C^m‖ < γ` and `‖A^{-m}‖ < γ⁻¹` hold in the sup norms
with `γ = K γ₀^m`; each orbit of `T` gives orbits `j ↦ z (k + m j)` of `T^[m]`.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace FixedPoints.Helpers.N4RetainedGraphAngular

section Norms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A seminorm on a finite-dimensional normed space is bounded by a multiple of the norm. -/
lemma seminorm_le_mul_norm (p : Seminorm ℝ V) : ∃ b : ℝ, 0 < b ∧ ∀ x, p x ≤ b * ‖x‖ := by
  classical
  set B := Module.finBasis ℝ V
  set e : V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    LinearMap.toContinuousLinearMap B.equivFun.toLinearMap
  set s : ℝ := ∑ i, p (B i) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => apply_nonneg p _
  refine ⟨s * ‖e‖ + 1, by positivity, fun x => ?_⟩
  have hx : (∑ i, B.equivFun x i • B i) = x := B.sum_equivFun x
  have hex : ∀ i, |B.equivFun x i| ≤ ‖e x‖ := fun i => by
    have := norm_le_pi_norm (e x) i
    rwa [Real.norm_eq_abs] at this
  calc p x = p (∑ i, B.equivFun x i • B i) := by rw [hx]
    _ ≤ ∑ i, p (B.equivFun x i • B i) := Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ = ∑ i, |B.equivFun x i| * p (B i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i, ‖e x‖ * p (B i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hex i) (apply_nonneg p _)
    _ = ‖e x‖ * s := by rw [hs, Finset.mul_sum]
    _ ≤ (‖e‖ * ‖x‖) * s := mul_le_mul_of_nonneg_right (e.le_opNorm x) hs0
    _ ≤ (s * ‖e‖ + 1) * ‖x‖ := by nlinarith [norm_nonneg e, norm_nonneg x]

/-- A definite seminorm on a finite-dimensional normed space bounds a multiple of the norm. -/
lemma mul_norm_le_seminorm (p : Seminorm ℝ V) (hp : ∀ x, p x = 0 → x = 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, a * ‖x‖ ≤ p x := by
  obtain ⟨b, hb, hpb⟩ := seminorm_le_mul_norm p
  by_cases htriv : ∀ x : V, x = 0
  · exact ⟨1, one_pos, fun x => by rw [htriv x, norm_zero, mul_zero]; exact apply_nonneg p _⟩
  push Not at htriv
  obtain ⟨x₁, hx₁⟩ := htriv
  have hcont : Continuous p := by
    refine (LipschitzWith.of_dist_le_mul (K := b.toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hb.le]
    exact (abs_sub_map_le_sub p x y).trans (hpb _)
  have hne : (sphere (0 : V) 1).Nonempty := by
    refine ⟨‖x₁‖⁻¹ • x₁, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx₁)]
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne hcont.continuousOn
  have hx₀n : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.1 hx₀
  have ha : 0 < p x₀ := by
    rcases (apply_nonneg p x₀).lt_or_eq with h | h
    · exact h
    · have := hp x₀ h.symm
      rw [this, norm_zero] at hx₀n
      exact absurd hx₀n zero_ne_one
  refine ⟨p x₀, ha, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, norm_zero, mul_zero]; exact apply_nonneg p _
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  have h1 : p x₀ ≤ p (‖x‖⁻¹ • x) := hmin hs
  rw [map_smul_eq_mul, norm_inv, norm_norm] at h1
  have := mul_le_mul_of_nonneg_left h1 hxn.le
  rwa [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul, mul_comm] at this

/-- From card `GC4.adapted_norms`: if `ρ(C) < γ` with `γ > 0`, then `‖C^m‖ ≤ K c^m` for some
`0 ≤ c < γ` and `K > 0`. -/
lemma exists_pow_norm_le (C : V →L[ℝ] V) (γ : ℝ) (hγ : 0 < γ)
    (h : spectralRadius ℂ ((C : V →ₗ[ℝ] V).baseChange ℂ) < ENNReal.ofReal γ) :
    ∃ c K : ℝ, 0 ≤ c ∧ c < γ ∧ 0 < K ∧ ∀ m : ℕ, ‖C ^ m‖ ≤ K * c ^ m := by
  obtain ⟨p, hp, c₀, hc₀, hpC⟩ := (FixedPoints.GC4.adapted_norms.{_, 0} (C : V →ₗ[ℝ] V) γ h).1
  obtain ⟨a, ha, hap⟩ := mul_norm_le_seminorm p hp
  obtain ⟨b, hb, hpb⟩ := seminorm_le_mul_norm p
  set c := max c₀ 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcγ : c < γ := max_lt hc₀ hγ
  have hstep : ∀ x, p (C x) ≤ c * p x := fun x => by
    have := hpC x
    simp only [ContinuousLinearMap.coe_coe] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg p _))
  have hpow : ∀ m : ℕ, ∀ x, p ((C ^ m) x) ≤ c ^ m * p x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp]
      calc p (C ((C ^ n) x)) ≤ c * p ((C ^ n) x) := hstep _
        _ ≤ c * (c ^ n * p x) := mul_le_mul_of_nonneg_left (ih x) hc0
        _ = c ^ (n + 1) * p x := by ring
  refine ⟨c, b / a, hc0, hcγ, div_pos hb ha, fun m => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 : a * ‖(C ^ m) x‖ ≤ c ^ m * (b * ‖x‖) :=
    (hap _).trans ((hpow m x).trans
      (mul_le_mul_of_nonneg_left (hpb x) (pow_nonneg hc0 m)))
  calc ‖(C ^ m) x‖ = a * ‖(C ^ m) x‖ / a := by field_simp
    _ ≤ c ^ m * (b * ‖x‖) / a := by gcongr
    _ = b / a * c ^ m * ‖x‖ := by ring

end Norms

section Dynamics

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The linear part `Λ (v, y) = (C v, A y)` of the normal form. -/
noncomputable def linPart (C : V →L[ℝ] V) (A : Y →L[ℝ] Y) : V × Y →L[ℝ] V × Y :=
  (C.comp (ContinuousLinearMap.fst ℝ V Y)).prod (A.comp (ContinuousLinearMap.snd ℝ V Y))

lemma linPart_apply (C : V →L[ℝ] V) (A : Y →L[ℝ] Y) (z : V × Y) :
    linPart C A z = (C z.1, A z.2) := rfl

lemma linPart_pow_apply (C : V →L[ℝ] V) (A : Y →L[ℝ] Y) (m : ℕ) (z : V × Y) :
    (linPart C A ^ m) z = ((C ^ m) z.1, (A ^ m) z.2) := by
  induction m generalizing z with
  | zero => simp
  | succ n ih => simp only [pow_succ', mul_apply_eq_comp, ih, linPart_apply]

/-- `(A⁻¹)^m ∘ A^m = id`. -/
lemma symm_pow_apply_pow_apply (A : Y ≃L[ℝ] Y) (m : ℕ) (y : Y) :
    ((A.symm : Y →L[ℝ] Y) ^ m) (((A : Y →L[ℝ] Y) ^ m) y) = y := by
  induction m generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (A.symm : Y →L[ℝ] Y), pow_succ' (A : Y →L[ℝ] Y), mul_apply_eq_comp,
      mul_apply_eq_comp]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply, ih]

/-- `A^m ∘ (A⁻¹)^m = id`. -/
lemma pow_apply_symm_pow_apply (A : Y ≃L[ℝ] Y) (m : ℕ) (y : Y) :
    ((A : Y →L[ℝ] Y) ^ m) (((A.symm : Y →L[ℝ] Y) ^ m) y) = y := by
  induction m generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (A : Y →L[ℝ] Y), pow_succ' (A.symm : Y →L[ℝ] Y), mul_apply_eq_comp,
      mul_apply_eq_comp]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply, ih]

/-- **Retained orbits of a normal form lie on a Lipschitz graph** (L4093–L4188). -/
theorem retained_graph_of_normal_form [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] (C : V →L[ℝ] V) (A : Y ≃L[ℝ] Y)
    (f : V × Y → V) (g : V × Y → Y) (r : ℝ)
    (hC : spectralRadius ℂ ((C : V →ₗ[ℝ] V).baseChange ℂ) ≤ 1)
    (hA : spectralRadius ℂ (((A.symm : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y).baseChange ℂ) < 1)
    (hr : 0 < r) (hf : ContDiffOn ℝ 1 f (ball 0 r)) (hg : ContDiffOn ℝ 1 g (ball 0 r))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf' : HasFDerivAt f (0 : V × Y →L[ℝ] V) 0) (hg' : HasFDerivAt g (0 : V × Y →L[ℝ] Y) 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      (∀ z ∈ ball (0 : V × Y) ρ, ((C z.1 + f z, A z.2 + g z) : V × Y) ∈ ball (0 : V × Y) r) ∧
      ∃ ψ : V → Y, (∃ K : ℝ≥0, LipschitzWith K ψ) ∧ ψ 0 = 0 ∧
        ∀ z : ℕ → V × Y, (∀ k, z k ∈ ball (0 : V × Y) ρ) →
          (∀ k, z (k + 1) = (C (z k).1 + f (z k), A (z k).2 + g (z k))) →
          ∀ k, (z k).2 = ψ (z k).1 := by
  classical
  set T : V × Y → V × Y := fun z => (C z.1 + f z, A z.2 + g z) with hTdef
  set Λ := linPart C (A : Y →L[ℝ] Y) with hΛ
  have hT0 : T 0 = 0 := by simp [hTdef, hf0, hg0]
  -- `T` is `C¹` at `0` with derivative `Λ`, and so is each iterate, with derivative `Λ^m`.
  have hTd : HasFDerivAt T Λ 0 := by
    have h1 : HasFDerivAt (fun z : V × Y => C z.1 + f z)
        (C.comp (ContinuousLinearMap.fst ℝ V Y) + 0) 0 :=
      ((C.comp (ContinuousLinearMap.fst ℝ V Y)).hasFDerivAt).add hf'
    have h2 : HasFDerivAt (fun z : V × Y => A z.2 + g z)
        ((A : Y →L[ℝ] Y).comp (ContinuousLinearMap.snd ℝ V Y) + 0) 0 :=
      (((A : Y →L[ℝ] Y).comp (ContinuousLinearMap.snd ℝ V Y)).hasFDerivAt).add hg'
    have h3 := h1.prodMk h2
    rw [add_zero, add_zero] at h3
    exact h3
  have hball0 : ball (0 : V × Y) r ∈ 𝓝 (0 : V × Y) := ball_mem_nhds 0 hr
  have hTc : ContDiffAt ℝ 1 T 0 :=
    ((C.contDiff.comp contDiff_fst).contDiffAt.add (hf.contDiffAt hball0)).prodMk
      (((A : Y →L[ℝ] Y).contDiff.comp contDiff_snd).contDiffAt.add (hg.contDiffAt hball0))
  have hTiter0 : ∀ m, T^[m] 0 = 0 := fun m => Function.iterate_fixed hT0 m
  have hTmc : ∀ m, ContDiffAt ℝ 1 (T^[m]) 0 := by
    intro m
    induction m with
    | zero => simpa using contDiffAt_id
    | succ n ih =>
      rw [Function.iterate_succ']
      have : ContDiffAt ℝ 1 T (T^[n] 0) := by rw [hTiter0]; exact hTc
      exact this.comp 0 ih
  have hTmd : ∀ m, HasFDerivAt (T^[m]) (Λ ^ m) 0 := fun m => hTd.iterate hT0 m
  -- `γ₀ > 1` with `ρ(C) < γ₀` and `ρ(A⁻¹) < γ₀⁻¹`.
  obtain ⟨t, -, hρt, ht1⟩ := ENNReal.lt_iff_exists_real_btwn.1 hA
  have ht1' : t < 1 := by
    rw [← ENNReal.ofReal_one] at ht1
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 ht1
  set s : ℝ := (max t 0 + 1) / 2 with hsdef
  have hs0 : 0 < s := by rw [hsdef]; positivity
  have hs1 : s < 1 := by
    rw [hsdef]
    have : max t 0 < 1 := max_lt ht1' one_pos
    linarith
  have hρs : spectralRadius ℂ (((A.symm : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y).baseChange ℂ) <
      ENNReal.ofReal s :=
    hρt.trans_le (ENNReal.ofReal_le_ofReal (by rw [hsdef]; linarith [le_max_left t 0]))
  set γ₀ : ℝ := s⁻¹ with hγ₀def
  have hγ₀ : 1 < γ₀ := one_lt_inv₀ hs0 |>.2 hs1
  have hγ₀0 : 0 < γ₀ := by linarith
  have hρC : spectralRadius ℂ ((C : V →ₗ[ℝ] V).baseChange ℂ) < ENNReal.ofReal γ₀ := by
    refine hC.trans_lt ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hγ₀0).2 hγ₀
  -- Power bounds from adapted norms (card `GC4.adapted_norms`).
  obtain ⟨c₁, K₁, hc₁0, hc₁γ, hK₁, hC₁⟩ := exists_pow_norm_le C γ₀ hγ₀0 hρC
  obtain ⟨c₂, K₂, hc₂0, hc₂s, hK₂, hA₂⟩ :=
    exists_pow_norm_le (A.symm : Y →L[ℝ] Y) s hs0 hρs
  set K : ℝ := K₁ + 1 with hKdef
  have hq0 : 0 ≤ c₂ * γ₀ := by positivity
  have hq1 : c₂ * γ₀ < 1 := by
    calc c₂ * γ₀ < s * γ₀ := mul_lt_mul_of_pos_right hc₂s hγ₀0
      _ = 1 := by rw [hγ₀def]; exact mul_inv_cancel₀ hs0.ne'
  have htend : Tendsto (fun m : ℕ => K₂ * K * (c₂ * γ₀) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (K₂ * K)
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists
  -- The iterate `T^[m]`: `γ = K γ₀^m` separates `‖C^m‖` and `‖A^{-m}‖⁻¹`.
  set γ : ℝ := K * γ₀ ^ m with hγdef
  have hγpow : 1 ≤ γ₀ ^ m := one_le_pow₀ hγ₀.le
  have hγpos : 0 < γ₀ ^ m := by positivity
  have hγ1 : 1 < γ := by
    calc (1 : ℝ) < K := by rw [hKdef]; linarith
      _ ≤ K * γ₀ ^ m := le_mul_of_one_le_right (by rw [hKdef]; linarith) hγpow
  have hCm : ‖C ^ m‖ < γ := by
    calc ‖C ^ m‖ ≤ K₁ * c₁ ^ m := hC₁ m
      _ ≤ K₁ * γ₀ ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₁0 hc₁γ.le m) hK₁.le
      _ < K * γ₀ ^ m := mul_lt_mul_of_pos_right (by rw [hKdef]; linarith) hγpos
  set A' : Y ≃L[ℝ] Y := ContinuousLinearEquiv.equivOfInverse ((A : Y →L[ℝ] Y) ^ m)
    ((A.symm : Y →L[ℝ] Y) ^ m) (symm_pow_apply_pow_apply A m)
    (pow_apply_symm_pow_apply A m) with hA'def
  have hA'symm : (A'.symm : Y →L[ℝ] Y) = (A.symm : Y →L[ℝ] Y) ^ m := rfl
  have hA'apply : ∀ y, A' y = ((A : Y →L[ℝ] Y) ^ m) y := fun y => rfl
  have hAm : ‖(A'.symm : Y →L[ℝ] Y)‖ < γ⁻¹ := by
    rw [hA'symm]
    refine (hA₂ m).trans_lt ?_
    have hpos : 0 < γ := by linarith
    rw [inv_eq_one_div, lt_div_iff₀ hpos]
    calc K₂ * c₂ ^ m * γ = K₂ * K * (c₂ * γ₀) ^ m := by rw [hγdef, mul_pow]; ring
      _ < 1 := hm
  -- The Lipschitz constant of the cut-off terms.
  set Ans := ‖(A'.symm : Y →L[ℝ] Y)‖ with hAns
  set M : ℝ := max (1 / (γ - ‖C ^ m‖)) (Ans / (1 - γ * Ans)) with hMdef
  have hM0 : 0 ≤ M := by
    have : 0 < γ - ‖C ^ m‖ := by linarith
    exact le_max_of_le_left (by positivity)
  set δ : ℝ≥0 := ⟨1 / (M + 1), by positivity⟩ with hδdef
  have hδr : (δ : ℝ) = 1 / (M + 1) := rfl
  have hδpos : 0 < δ := by
    rw [← NNReal.coe_pos, hδr]
    positivity
  have hδM : (δ : ℝ) * M < 1 := by
    rw [hδr, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
    linarith
  -- Cutoff of the nonlinear part of `T^[m]` (card `GC4.cutoff_nonlinear_terms`).
  set h : V × Y → V × Y := fun z => T^[m] z - (Λ ^ m) z with hhdef
  have hhc : ContDiffAt ℝ 1 h 0 := (hTmc m).sub (Λ ^ m).contDiff.contDiffAt
  have hh0 : h 0 = 0 := by simp [hhdef, hTiter0]
  have hhd : fderiv ℝ h 0 = 0 := by
    have hd : HasFDerivAt h (Λ ^ m - Λ ^ m) 0 := (hTmd m).sub (Λ ^ m).hasFDerivAt
    rw [hd.fderiv, sub_self]
  obtain ⟨rc, hrc, h', hLip, hEq⟩ :=
    FixedPoints.GC4.cutoff_nonlinear_terms h hhc hh0 hhd δ hδpos
  set fm : V × Y → V := fun z => (h' z).1 with hfmdef
  set gm : V × Y → Y := fun z => (h' z).2 with hgmdef
  have hfm : LipschitzWith δ fm := by
    have := LipschitzWith.prod_fst.comp hLip
    rw [one_mul] at this
    exact this
  have hgm : LipschitzWith δ gm := by
    have := LipschitzWith.prod_snd.comp hLip
    rw [one_mul] at this
    exact this
  have hh'0 : h' 0 = 0 := by rw [hEq (mem_ball_self hrc), hh0]
  have hfm0 : fm 0 = 0 := by simp [hfmdef, hh'0]
  have hgm0 : gm 0 = 0 := by simp [hgmdef, hh'0]
  -- The Lyapunov–Perron graph (card `GC4.center_stable_lipschitz_graph`).
  obtain ⟨ψ, hψL, hψ0, hgraph⟩ :=
    FixedPoints.GC4.center_stable_lipschitz_graph (C ^ m) A' γ δ fm gm hγ1 hCm hAm hfm hgm
      hfm0 hgm0 hδM
  -- The radius `ρ`.
  obtain ⟨ε, hε, hTε⟩ := Metric.continuousAt_iff.1 hTc.continuousAt r hr
  refine ⟨min (min r rc) ε, by positivity, (min_le_left _ _).trans (min_le_left _ _),
    fun z hz => ?_, ψ, hψL, hψ0, fun z hz hrec k => ?_⟩
  · have hzε : dist z 0 < ε := (mem_ball.1 hz).trans_le (min_le_right _ _)
    have := hTε hzε
    rw [hT0] at this
    exact mem_ball.2 this
  · have hrecT : ∀ k, z (k + 1) = T (z k) := hrec
    have hiter : ∀ k j, z (k + j) = T^[j] (z k) := by
      intro k j
      induction j with
      | zero => simp
      | succ j ih => rw [← add_assoc, hrecT, ih, Function.iterate_succ_apply']
    set w : ℕ → V × Y := fun j => z (k + m * j) with hwdef
    have hw : ∀ j, (w (j + 1)).1 = (C ^ m) (w j).1 + fm (w j) ∧
        (w (j + 1)).2 = A' (w j).2 + gm (w j) := by
      intro j
      have hwj : w j ∈ ball (0 : V × Y) rc :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (hz _)
      have e0 : w (j + 1) = T^[m] (w j) := by
        simp only [hwdef]
        rw [show k + m * (j + 1) = (k + m * j) + m by ring, hiter (k + m * j) m]
      have e1 : T^[m] (w j) = (Λ ^ m) (w j) + h' (w j) := by
        rw [hEq hwj]
        exact (add_sub_cancel _ _).symm
      rw [e0, e1, hΛ, linPart_pow_apply, hA'apply]
      exact ⟨rfl, rfl⟩
    have hsub : Set.range w ⊆ ball (0 : V × Y) (min (min r rc) ε) := by
      rintro _ ⟨j, rfl⟩
      exact hz _
    have hb : Bornology.IsBounded (Set.range w) := isBounded_ball.subset hsub
    have := hgraph w hb hw 0
    simpa [hwdef] using this

end Dynamics

end FixedPoints.Helpers.N4RetainedGraphAngular
