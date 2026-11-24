import Mathlib
import FixedPoints.Cards.GC4.center_stable_lipschitz_graph
import FixedPoints.Cards.GC4.cutoff_nonlinear_terms

/-!
# Retained points near a hyperbolic fixed point lie on a Lipschitz graph (teacher route)

Let `F : ℝⁿ → ℝⁿ` fix `x₀`, be `C¹` there with derivative `L`, and suppose that in the coordinates
given by a continuous linear equivalence `B` the derivative `L` is diagonal with entries `lam i`:
`|lam i| > 1` on a set `I` of indices, `|lam i| < 1` off `I`, exactly one entry `lam i₀` is zero.
Let `d : ℝⁿ → ℝ` be strictly differentiable at `x₀` with nonzero derivative `G` that vanishes on the
range of `L`. Then `x₀` has an open neighbourhood `W` and a constant `K` such that any two points of
`W` with `d = 0` whose forward iterates stay in `W` satisfy
`|p i - q i| ≤ K * ∑_{j ∉ I, j ≠ i₀} |(B p)_j - (B q)_j|`.

The proof is the manuscript's Lyapunov–Perron argument:

* in the coordinates `B (· - x₀)` the map is `x ↦ Λ x + H x` with `Λ` diagonal and `H` of first
  order zero; the card `GC4.cutoff_nonlinear_terms` replaces `H` by a globally Lipschitz map equal to
  it on a ball;
* split the coordinates into the non-expanding ones (off `I`, contracting part `C`, including the
  direction `i₀` with eigenvalue `0`) and the expanding ones (on `I`, part `A`); the sup norm is
  already adapted to the diagonal maps;
* the card `GC4.center_stable_lipschitz_graph` puts every bounded orbit on the graph of a Lipschitz
  map `ψ` from the first factor to the second;
* the constraint `d = 0` removes the direction `i₀`: `G` is a nonzero multiple of the `i₀`-th
  coordinate of `B`, and strict differentiability bounds the `i₀`-th coordinate difference by the
  others.
-/

open Set Filter Topology
open scoped NNReal

namespace FixedPoints.Helpers.N4RetainedGraphTeacher

variable {n : ℕ}

/-- The diagonal map with entries `d i`. -/
noncomputable def diagCLM (d : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => d i • ContinuousLinearMap.proj i

lemma diagCLM_apply (d x : Fin n → ℝ) (i : Fin n) : diagCLM d x i = d i * x i := by
  simp [diagCLM]

lemma norm_diagCLM_le (d : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, |d i| ≤ c) :
    ‖diagCLM d‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [diagCLM_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (h i) (norm_le_pi_norm x i) (norm_nonneg _) hc

/-- The diagonal equivalence with nonzero entries `d i`. -/
noncomputable def diagCLE (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (diagCLM d) (diagCLM fun i => (d i)⁻¹)
    (fun x => by funext i; simp [diagCLM_apply, hd i])
    (fun x => by funext i; simp [diagCLM_apply, hd i])

lemma diagCLE_apply (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) (x : Fin n → ℝ) :
    diagCLE d hd x = diagCLM d x := rfl

lemma diagCLE_symm_coe (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    ((diagCLE d hd).symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = diagCLM fun i => (d i)⁻¹ := rfl

/-- Finitely many reals of modulus less than one are bounded in modulus by a number less than one. -/
lemma exists_uniform_lt_one (c : Fin n → ℝ) (h : ∀ i, |c i| < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ i, |c i| ≤ a := by
  refine ⟨((Finset.univ.sup fun i => ‖c i‖₊ : ℝ≥0) : ℝ), NNReal.coe_nonneg _, ?_, fun i => ?_⟩
  · have hlt : (Finset.univ.sup fun i => ‖c i‖₊) < (1 : ℝ≥0) := by
      refine (Finset.sup_lt_iff (by simp)).2 fun i _ => ?_
      have := h i
      rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs]
      simpa using this
    exact_mod_cast hlt
  · have hle : ‖c i‖₊ ≤ Finset.univ.sup fun i => ‖c i‖₊ :=
      Finset.le_sup (f := fun i => ‖c i‖₊) (Finset.mem_univ i)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs] at hle
    exact hle

/-- The mask keeping the coordinates in `S`. -/
noncomputable def mask (S : Finset (Fin n)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  diagCLM fun i => if i ∈ S then 1 else 0

lemma mask_apply (S : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    mask S x i = if i ∈ S then x i else 0 := by
  simp only [mask, diagCLM_apply]
  split_ifs <;> simp

lemma norm_mask_le (S : Finset (Fin n)) : ‖mask S‖ ≤ 1 := by
  refine norm_diagCLM_le _ 1 zero_le_one fun i => ?_
  split_ifs <;> simp

lemma norm_mask_apply_le (S : Finset (Fin n)) (x : Fin n → ℝ) : ‖mask S x‖ ≤ ‖x‖ := by
  have h1 := (mask S).le_opNorm x
  have h2 : ‖mask S‖ * ‖x‖ ≤ 1 * ‖x‖ :=
    mul_le_mul_of_nonneg_right (norm_mask_le S) (norm_nonneg x)
  linarith

lemma mask_add_mask (S : Finset (Fin n)) (x : Fin n → ℝ) :
    mask Sᶜ x + mask S x = x := by
  funext i
  simp only [Pi.add_apply, mask_apply, Finset.mem_compl]
  split_ifs <;> simp

lemma lipschitz_mask (S : Finset (Fin n)) : LipschitzWith 1 (mask S) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  simpa using norm_mask_apply_le S (x - y)

/-- A nonzero functional vanishing on the range of a map diagonal in the coordinates `B` with exactly
one zero entry `lam i₀` is a nonzero multiple of the `i₀`-th coordinate. -/
lemma functional_eq_coord (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (G : (Fin n → ℝ) →L[ℝ] ℝ)
    (B : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (lam : Fin n → ℝ) (i₀ : Fin n)
    (hdiag : ∀ z i, B (L z) i = lam i * B z i) (h0 : lam i₀ = 0)
    (hne : ∀ i, i ≠ i₀ → lam i ≠ 0) (hG : G ≠ 0) (hGL : ∀ z, G (L z) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z, G z = c * B z i₀ := by
  -- `G ∘ B⁻¹` vanishes on vectors with zero `i₀`-th coordinate.
  have hvan : ∀ x : Fin n → ℝ, x i₀ = 0 → G (B.symm x) = 0 := by
    intro x hx
    set y : Fin n → ℝ := fun i => if i = i₀ then 0 else x i / lam i with hy
    have hLy : L (B.symm y) = B.symm x := by
      apply B.injective
      rw [B.apply_symm_apply]
      funext i
      rw [hdiag, B.apply_symm_apply, hy]
      by_cases hi : i = i₀
      · subst hi; simp [h0, hx]
      · simp only [hi, ite_false]
        field_simp [hne i hi]
    rw [← hLy, hGL]
  set e : Fin n → ℝ := Pi.single i₀ 1 with he
  refine ⟨G (B.symm e), ?_, fun z => ?_⟩
  · intro hc
    apply hG
    ext z
    have hz := hvan (B z - B z i₀ • e) (by simp [he])
    rw [map_sub, map_smul, map_sub, map_smul, B.symm_apply_apply, hc, smul_zero, sub_zero] at hz
    simpa using hz
  · have hz := hvan (B z - B z i₀ • e) (by simp [he])
    rw [map_sub, map_smul, map_sub, map_smul, B.symm_apply_apply, sub_eq_zero] at hz
    rw [hz, smul_eq_mul, mul_comm]

/-- In the coordinates `x = B (v - x₀)` the map is `x ↦ Λ x + H x` with `Λ` the diagonal map of the
eigenvalues; on a ball, `H` agrees with a globally `δ`-Lipschitz map of the split coordinates
(the card `GC4.cutoff_nonlinear_terms`). -/
lemma cutoff_conjugate (F : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (lam : Fin n → ℝ) (I : Finset (Fin n))
    (hfix : F x₀ = x₀) (hF : ContDiffAt ℝ 1 F x₀) (hL : HasFDerivAt F L x₀)
    (hdiag : ∀ z i, B (L z) i = lam i * B z i) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∃ h' : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ),
      LipschitzWith δ h' ∧
      ∀ x : Fin n → ℝ, ‖x‖ < r →
        B (F (x₀ + B.symm x) - x₀) = diagCLM lam x + h' (mask Iᶜ x, mask I x) := by
  set H : (Fin n → ℝ) → (Fin n → ℝ) := fun x => B (F (x₀ + B.symm x) - x₀) - diagCLM lam x
    with hHdef
  set h : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun z => H (z.1 + z.2) with hhdef
  have hin : HasFDerivAt (fun x : Fin n → ℝ => x₀ + B.symm x)
      (B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 :=
    (B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).hasFDerivAt.const_add x₀
  have hL' : HasFDerivAt F L (x₀ + B.symm 0) := by simpa using hL
  have hHd : HasFDerivAt H ((B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp
      (L.comp (B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) - diagCLM lam) 0 :=
    ((B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).hasFDerivAt.comp 0
      ((hL'.comp 0 hin).sub_const x₀)).sub (diagCLM lam).hasFDerivAt
  have hzero : (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp
      (L.comp (B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) - diagCLM lam = 0 := by
    ext z i
    simp [hdiag, diagCLM_apply]
  rw [hzero] at hHd
  have hHd' : HasFDerivAt H (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      ((0 : (Fin n → ℝ) × (Fin n → ℝ)).1 + (0 : (Fin n → ℝ) × (Fin n → ℝ)).2) := by
    simpa using hHd
  have hadd : HasFDerivAt (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 + z.2)
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ) +
        ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) 0 :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have hhd : HasFDerivAt h ((0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ) +
        ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) 0 :=
    hHd'.comp (f := fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 + z.2) 0 hadd
  have hcd : ContDiffAt ℝ 1 H 0 := by
    have hF' : ContDiffAt ℝ 1 F (x₀ + B.symm 0) := by simpa using hF
    have h1 : ContDiffAt ℝ 1 (fun x : Fin n → ℝ => x₀ + B.symm x) 0 :=
      contDiffAt_const.add (B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).contDiff.contDiffAt
    exact ((B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).contDiff.contDiffAt.comp 0
      ((hF'.comp 0 h1).sub contDiffAt_const)).sub (diagCLM lam).contDiff.contDiffAt
  have hhc : ContDiffAt ℝ 1 h 0 := by
    have hcd' : ContDiffAt ℝ 1 H
        ((0 : (Fin n → ℝ) × (Fin n → ℝ)).1 + (0 : (Fin n → ℝ) × (Fin n → ℝ)).2) := by
      simpa using hcd
    exact hcd'.comp (f := fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 + z.2) 0
      (contDiffAt_fst.add contDiffAt_snd)
  have hh0 : h 0 = 0 := by simp [hhdef, hHdef, hfix]
  have hfd : fderiv ℝ h 0 = 0 := by rw [hhd.fderiv]; simp
  obtain ⟨r, hr, h', hLip, hEq⟩ := FixedPoints.GC4.cutoff_nonlinear_terms h hhc hh0 hfd δ hδ
  refine ⟨r, hr, h', hLip, fun x hx => ?_⟩
  have hmem : (mask Iᶜ x, mask I x) ∈ Metric.ball (0 : (Fin n → ℝ) × (Fin n → ℝ)) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt ((norm_mask_apply_le _ _).trans_lt hx) ((norm_mask_apply_le _ _).trans_lt hx)
  rw [hEq hmem]
  simp only [hhdef, hHdef, mask_add_mask]
  abel

/-- **Retained points near a hyperbolic fixed point (teacher route).** Under the hypotheses of the
module docstring, retained points with `d = 0` lie on a Lipschitz graph over the contracting
coordinates other than `i₀`. -/
theorem retained_lipschitz_of_hyperbolic
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (d : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (G : (Fin n → ℝ) →L[ℝ] ℝ)
    (B : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (lam : Fin n → ℝ) (I : Finset (Fin n)) (i₀ : Fin n)
    (hfix : F x₀ = x₀) (hF : ContDiffAt ℝ 1 F x₀) (hL : HasFDerivAt F L x₀)
    (hdiag : ∀ z i, B (L z) i = lam i * B z i)
    (hI : ∀ i ∈ I, 1 < |lam i|) (hIc : ∀ i ∉ I, |lam i| < 1)
    (h0 : lam i₀ = 0) (hne : ∀ i, i ≠ i₀ → lam i ≠ 0)
    (hd : HasStrictFDerivAt d G x₀) (hG : G ≠ 0) (hGL : ∀ z, G (L z) = 0) :
    ∃ W : Set (Fin n → ℝ), IsOpen W ∧ x₀ ∈ W ∧ ∃ K : ℝ,
      ∀ p ∈ W, ∀ q ∈ W, d p = 0 → d q = 0 →
        (∀ k : ℕ, F^[k] p ∈ W) → (∀ k : ℕ, F^[k] q ∈ W) →
        ∀ i, |p i - q i| ≤ K * ∑ j ∈ Iᶜ.erase i₀, |B p j - B q j| := by
  classical
  -- The linear parts on the two factors: `C` on the non-expanding coordinates, `A` on the
  -- expanding ones (padded by `2` off `I`).
  set C := diagCLM (fun i => if i ∈ I then 0 else lam i) with hCdef
  set dA : Fin n → ℝ := fun i => if i ∈ I then lam i else 2 with hdA
  have hdA0 : ∀ i, dA i ≠ 0 := by
    intro i
    simp only [hdA]
    split_ifs with h
    · intro h'
      have := hI i h
      rw [h', abs_zero] at this
      linarith
    · norm_num
  set A := diagCLE dA hdA0 with hAdef
  obtain ⟨a, ha0, ha1, ha⟩ := exists_uniform_lt_one (fun i => if i ∈ I then 0 else lam i) (by
    intro i
    split_ifs with h
    · simp
    · exact hIc i h)
  obtain ⟨b, hb0, hb1, hb⟩ := exists_uniform_lt_one (fun i => (dA i)⁻¹) (by
    intro i
    simp only [hdA]
    split_ifs with h
    · rw [abs_inv]
      exact inv_lt_one_of_one_lt₀ (hI i h)
    · norm_num)
  have hCn : ‖C‖ ≤ a := norm_diagCLM_le _ a ha0 ha
  have hAn : ‖(A.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖ ≤ b := by
    rw [hAdef, diagCLE_symm_coe]
    exact norm_diagCLM_le _ b hb0 hb
  set γ : ℝ := 2 / (1 + b) with hγdef
  have hγ1 : 1 < γ := by
    rw [hγdef, lt_div_iff₀ (by linarith)]
    linarith
  have hγC : ‖C‖ < γ := by linarith
  have hγinv : γ⁻¹ = (1 + b) / 2 := by rw [hγdef, inv_div]
  have hγA : ‖(A.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖ < γ⁻¹ := by
    rw [hγinv]
    linarith
  set Ans := ‖(A.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖ with hAns
  set m : ℝ := max (1 / (γ - ‖C‖)) (Ans / (1 - γ * Ans)) with hmdef
  have hm0 : 0 ≤ m := by
    have : 0 < γ - ‖C‖ := by linarith
    exact le_max_of_le_left (by positivity)
  set δ : ℝ≥0 := ⟨1 / (m + 1), by positivity⟩ with hδdef
  have hδr : (δ : ℝ) = 1 / (m + 1) := rfl
  have hδpos : 0 < δ := by
    rw [← NNReal.coe_pos, hδr]
    positivity
  have hδm : (δ : ℝ) * m < 1 := by
    rw [hδr, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
    linarith
  -- The cut-off nonlinear terms on the two factors.
  obtain ⟨r, hr, h', hLip, hconj⟩ := cutoff_conjugate F x₀ L B lam I hfix hF hL hdiag δ hδpos
  set f : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun z => mask Iᶜ (h' z) with hfdef
  set g : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun z => mask I (h' z) with hgdef
  have hf : LipschitzWith δ f := by
    have := (lipschitz_mask Iᶜ).comp hLip
    rw [one_mul] at this
    exact this
  have hg : LipschitzWith δ g := by
    have := (lipschitz_mask I).comp hLip
    rw [one_mul] at this
    exact this
  have hh'0 : h' 0 = 0 := by
    have := (hconj 0 (by simpa using hr)).symm
    simp [hfix] at this
    rwa [Prod.mk_zero_zero] at this
  have hf0 : f 0 = 0 := by simp [hfdef, hh'0]
  have hg0 : g 0 = 0 := by simp [hgdef, hh'0]
  -- The Lyapunov–Perron graph (card `GC4.center_stable_lipschitz_graph`).
  obtain ⟨ψ, ⟨Kψ, hψ⟩, -, hgraph⟩ :=
    FixedPoints.GC4.center_stable_lipschitz_graph C A γ δ f g hγ1 hγC hγA hf hg hf0 hg0 hδm
  have hretained : ∀ p, (∀ k : ℕ, ‖B (F^[k] p - x₀)‖ < r) →
      mask I (B (p - x₀)) = ψ (mask Iᶜ (B (p - x₀))) := by
    intro p hp
    set z : ℕ → (Fin n → ℝ) × (Fin n → ℝ) :=
      fun k => (mask Iᶜ (B (F^[k] p - x₀)), mask I (B (F^[k] p - x₀))) with hzdef
    have hzb : Bornology.IsBounded (Set.range z) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨r, ?_⟩
      rintro _ ⟨k, rfl⟩
      rw [hzdef, Prod.norm_def]
      exact max_le ((norm_mask_apply_le _ _).trans (hp k).le)
        ((norm_mask_apply_le _ _).trans (hp k).le)
    have hrec : ∀ k, (z (k + 1)).1 = C (z k).1 + f (z k) ∧
        (z (k + 1)).2 = A (z k).2 + g (z k) := by
      intro k
      have hk := hconj (B (F^[k] p - x₀)) (hp k)
      rw [B.symm_apply_apply, add_sub_cancel] at hk
      have hx1 : B (F^[k + 1] p - x₀) = diagCLM lam (B (F^[k] p - x₀)) + h' (z k) := by
        rw [Function.iterate_succ_apply']
        exact hk
      constructor
      · change mask Iᶜ (B (F^[k + 1] p - x₀)) = C (mask Iᶜ (B (F^[k] p - x₀))) + f (z k)
        rw [hx1, map_add]
        congr 1
        funext i
        simp only [mask_apply, diagCLM_apply, hCdef, Finset.mem_compl]
        split_ifs <;> simp
      · change mask I (B (F^[k + 1] p - x₀)) = A (mask I (B (F^[k] p - x₀))) + g (z k)
        rw [hx1, map_add, hAdef, diagCLE_apply]
        congr 1
        funext i
        simp only [mask_apply, diagCLM_apply, hdA]
        split_ifs <;> simp
    simpa [hzdef] using hgraph z hzb hrec 0
  -- The constraint `d = 0` removes the direction `i₀`.
  obtain ⟨c, hc0, hGc⟩ := functional_eq_coord L G B lam i₀ hdiag h0 hne hG hGL
  have hcpos : 0 < |c| := abs_pos.mpr hc0
  set K2 : ℝ := ‖(B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖ * (1 + Kψ) with hK2def
  have hK2 : 0 ≤ K2 := by positivity
  set ε : ℝ := |c| / (2 * (K2 + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεK : ε * K2 ≤ |c| / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hev := (hasStrictFDerivAt_iff_isLittleO.mp hd).def hε
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨{v | ‖B (v - x₀)‖ < r} ∩ Metric.ball x₀ ρ, ?_, ?_, 2 * K2, ?_⟩
  · refine IsOpen.inter ?_ Metric.isOpen_ball
    exact isOpen_lt ((B.continuous.comp (continuous_id.sub continuous_const)).norm)
      continuous_const
  · refine ⟨?_, Metric.mem_ball_self hρ⟩
    simpa using hr
  intro p hp q hq hdp hdq hpW hqW i
  have hpg := hretained p fun k => (hpW k).1
  have hqg := hretained q fun k => (hqW k).1
  set Δ : Fin n → ℝ := B p - B q with hΔdef
  have hΔ : B (p - x₀) - B (q - x₀) = Δ := by
    rw [hΔdef, map_sub, map_sub]
    abel
  have hY : ‖mask I Δ‖ ≤ Kψ * ‖mask Iᶜ Δ‖ := by
    have h1 := hψ.norm_sub_le (mask Iᶜ (B (p - x₀))) (mask Iᶜ (B (q - x₀)))
    have e1 : ψ (mask Iᶜ (B (p - x₀))) - ψ (mask Iᶜ (B (q - x₀))) = mask I Δ := by
      rw [← hpg, ← hqg, ← map_sub, hΔ]
    have e2 : mask Iᶜ (B (p - x₀)) - mask Iᶜ (B (q - x₀)) = mask Iᶜ Δ := by
      rw [← map_sub, hΔ]
    rw [e1, e2] at h1
    exact h1
  set S : ℝ := ∑ j ∈ Iᶜ.erase i₀, |Δ j| with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hX : ‖mask Iᶜ Δ‖ ≤ |Δ i₀| + S := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [mask_apply, Real.norm_eq_abs]
    split_ifs with hj
    · by_cases h : j = i₀
      · subst h
        linarith
      · have : |Δ j| ≤ S :=
          Finset.single_le_sum (f := fun j => |Δ j|) (fun _ _ => abs_nonneg _)
            (Finset.mem_erase.2 ⟨h, hj⟩)
        linarith [abs_nonneg (Δ i₀)]
    · simp only [abs_zero]
      positivity
  have hΔn : ‖Δ‖ ≤ (1 + Kψ) * (|Δ i₀| + S) := by
    have hsplit : ‖Δ‖ ≤ ‖mask Iᶜ Δ‖ + ‖mask I Δ‖ := by
      conv_lhs => rw [← mask_add_mask I Δ]
      exact norm_add_le _ _
    have hKψ : (0 : ℝ) ≤ Kψ := Kψ.2
    nlinarith [norm_nonneg (mask Iᶜ Δ)]
  have hpq : p - q = B.symm Δ := by
    rw [hΔdef, ← map_sub, B.symm_apply_apply]
  have hpqn : ‖p - q‖ ≤ K2 * (|Δ i₀| + S) := by
    rw [hpq]
    calc ‖B.symm Δ‖ ≤ ‖(B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖ * ‖Δ‖ :=
          (B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).le_opNorm Δ
      _ ≤ ‖(B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖ * ((1 + Kψ) * (|Δ i₀| + S)) :=
          mul_le_mul_of_nonneg_left hΔn (norm_nonneg _)
      _ = K2 * (|Δ i₀| + S) := by rw [hK2def]; ring
  have hmemρ : dist (p, q) (x₀, x₀) < ρ := by
    rw [Prod.dist_eq]
    exact max_lt hp.2 hq.2
  have hdet := hball hmemρ
  simp only [hdp, hdq, sub_zero, zero_sub, norm_neg] at hdet
  rw [hGc, map_sub, Real.norm_eq_abs, abs_mul] at hdet
  change |c| * |Δ i₀| ≤ ε * ‖p - q‖ at hdet
  have hi0 : |Δ i₀| ≤ S := by
    have h1 : |c| * |Δ i₀| ≤ ε * K2 * (|Δ i₀| + S) := by
      calc |c| * |Δ i₀| ≤ ε * ‖p - q‖ := hdet
        _ ≤ ε * (K2 * (|Δ i₀| + S)) := mul_le_mul_of_nonneg_left hpqn hε.le
        _ = ε * K2 * (|Δ i₀| + S) := by ring
    have h2 : ε * K2 * (|Δ i₀| + S) ≤ |c| / 2 * (|Δ i₀| + S) :=
      mul_le_mul_of_nonneg_right hεK (by positivity)
    by_contra! hcon
    have := mul_pos hcpos (sub_pos.2 hcon)
    nlinarith
  calc |p i - q i| = ‖(p - q) i‖ := by rw [Real.norm_eq_abs, Pi.sub_apply]
    _ ≤ ‖p - q‖ := norm_le_pi_norm (p - q) i
    _ ≤ K2 * (|Δ i₀| + S) := hpqn
    _ ≤ K2 * (S + S) := mul_le_mul_of_nonneg_left (by linarith) hK2
    _ = 2 * K2 * S := by ring

end FixedPoints.Helpers.N4RetainedGraphTeacher
