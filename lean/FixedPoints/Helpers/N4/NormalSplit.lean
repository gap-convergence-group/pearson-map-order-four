import FixedPoints.GC4Angular

/-!
# Splitting a real `3 × 3` matrix with real eigenvalues by modulus

Linear algebra for the card `normal_form_rank_two` (72d6), manuscript `global_convergence_n4`
L4077–L4089: a real `3 × 3` matrix `M` whose characteristic polynomial is
`∏ i, (X - C (lam i))` with real `lam i`, with `det M ≠ 0` and at least one `|lam i| > 1`, splits
along `V_s = ker p_s(M)` and `V_u = ker p_u(M)`, where `p_s` (resp. `p_u`) collects the factors with
`|lam i| ≤ 1` (resp. `> 1`). In coordinates `Q : ℝ³ ≃ ℝ^(3-u) × ℝ^u` the matrix becomes
`C_s ⊕ A`; `ρ(C) ≤ 1` for `C (s, e) = (C_s s, 0)` and `ρ(A⁻¹) < 1` (spectral radii of the
complexifications).

* `aeval_intertwine`: `b ∘ g = g ∘ a` gives `p(b) ∘ g = g ∘ p(a)`.
* `spectralRadius_le_of_aeval`, `spectralRadius_inv_lt_one_of_aeval`: bounds on the spectral
  radius of the complexification from an annihilating real polynomial.
* `split_by_modulus`: the splitting.
-/

open Polynomial Matrix
open scoped ENNReal NNReal

namespace FixedPoints.Helpers.N4NormalSplit

/-- Polynomials in intertwined endomorphisms are intertwined. -/
lemma aeval_intertwine {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (a : Module.End R M) (b : Module.End R N) (g : M →ₗ[R] N)
    (h : ∀ x, b (g x) = g (a x)) (q : R[X]) (x : M) :
    aeval b q (g x) = g (aeval a q x) := by
  have hpow : ∀ n : ℕ, ∀ x, (b ^ n) (g x) = g ((a ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h, ih]
  induction q using Polynomial.induction_on' generalizing x with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, hpow,
      map_smul]

/-- An endomorphism annihilated by a polynomial: its complexification has spectral radius at most
any bound on the moduli of the complex roots. -/
lemma spectralRadius_le_of_aeval {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] V) (q : ℝ[X]) (hq : aeval f q = 0) (r : ℝ≥0∞)
    (hr : ∀ z : ℂ, (q.map (algebraMap ℝ ℂ)).eval z = 0 → (‖z‖₊ : ℝ≥0∞) ≤ r) :
    spectralRadius ℂ (f.baseChange ℂ) ≤ r := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  apply hr
  have h1 := Module.End.aeval_apply_of_hasEigenvector (p := q.map (algebraMap ℝ ℂ)) hx
  rw [aeval_map_algebraMap] at h1
  have h2 : aeval (f.baseChange ℂ) q = 0 := by
    have := aeval_algHom_apply (Module.End.baseChangeHom ℝ ℂ V) f q
    rw [hq, map_zero] at this
    exact this
  rw [h2, LinearMap.zero_apply] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_right hx.2

/-- The inverse of an invertible endomorphism annihilated by a polynomial whose complex roots all
have modulus greater than one: its complexification has spectral radius less than one. -/
lemma spectralRadius_inv_lt_one_of_aeval {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : V ≃ₗ[ℝ] V) (q : ℝ[X]) (hq : aeval (A : V →ₗ[ℝ] V) q = 0)
    (hr : ∀ z : ℂ, (q.map (algebraMap ℝ ℂ)).eval z = 0 → 1 < ‖z‖) :
    spectralRadius ℂ ((A.symm : V →ₗ[ℝ] V).baseChange ℂ) < 1 := by
  rw [spectralRadius_eq_of_unital]
  set S := spectrum ℂ ((A.symm : V →ₗ[ℝ] V).baseChange ℂ) with hS
  have hfin : S.Finite := Module.End.finite_spectrum _
  have hsup : (⨆ k ∈ S, (‖k‖₊ : ℝ≥0∞)) = hfin.toFinset.sup (fun k => (‖k‖₊ : ℝ≥0∞)) := by
    rw [Finset.sup_eq_iSup]
    simp only [Set.Finite.mem_toFinset]
  rw [hsup, Finset.sup_lt_iff (by simp)]
  intro z hz
  rw [Set.Finite.mem_toFinset, hS, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hxe : ((A.symm : V →ₗ[ℝ] V).baseChange ℂ) x = z • x :=
    Module.End.mem_eigenspace_iff.mp hx.1
  have hcomp : ((A : V →ₗ[ℝ] V).baseChange ℂ) (((A.symm : V →ₗ[ℝ] V).baseChange ℂ) x) = x := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have : (A : V →ₗ[ℝ] V) ∘ₗ (A.symm : V →ₗ[ℝ] V) = LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.baseChange_id, LinearMap.id_apply]
  rw [hxe, map_smul] at hcomp
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hcomp
    exact hx.2 hcomp.symm
  have hAx : ((A : V →ₗ[ℝ] V).baseChange ℂ) x = z⁻¹ • x := by
    rw [← hcomp, smul_smul, inv_mul_cancel₀ hz0, one_smul, hcomp]
  have hev : Module.End.HasEigenvector ((A : V →ₗ[ℝ] V).baseChange ℂ) z⁻¹ x :=
    ⟨Module.End.mem_eigenspace_iff.mpr hAx, hx.2⟩
  have h1 := Module.End.aeval_apply_of_hasEigenvector (p := q.map (algebraMap ℝ ℂ)) hev
  rw [aeval_map_algebraMap] at h1
  have h2 : aeval ((A : V →ₗ[ℝ] V).baseChange ℂ) q = 0 := by
    have := aeval_algHom_apply (Module.End.baseChangeHom ℝ ℂ V) (A : V →ₗ[ℝ] V) q
    rw [hq, map_zero] at this
    exact this
  rw [h2, LinearMap.zero_apply] at h1
  have hroot := hr _ ((smul_eq_zero.mp h1.symm).resolve_right hx.2)
  rw [norm_inv] at hroot
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hlt : ‖z‖ < 1 := by
    have := (one_lt_inv₀ hpos).mp hroot
    exact this
  have : ‖z‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe]; simpa using hlt
  exact_mod_cast this

/-- A root of a product of linear factors over `ℂ` is one of the factors' roots. -/
lemma eval_map_prod_eq_zero {s : Finset (Fin 3)} (lam : Fin 3 → ℝ) (z : ℂ)
    (hz : ((∏ i ∈ s, (X - C (lam i))).map (algebraMap ℝ ℂ)).eval z = 0) :
    ∃ i ∈ s, z = (lam i : ℂ) := by
  rw [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, hi, h0⟩ := hz
  refine ⟨i, hi, ?_⟩
  simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at h0
  rw [sub_eq_zero] at h0
  simpa using h0

/-- The splitting of `M` along the generalized eigenspaces for eigenvalues of modulus at most one
and greater than one (L4077–L4089). -/
theorem split_by_modulus (M : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ)
    (hchar : M.charpoly = ∏ i, (X - C (lam i))) (hdet : IsUnit M.det)
    (hu : ∃ i, 1 < |lam i|) :
    ∃ (u : ℕ) (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
      (Cs : (Fin (3 - u) → ℝ) →L[ℝ] (Fin (3 - u) → ℝ)) (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ)),
      1 ≤ u ∧
      (∀ x : Fin 3 → ℝ, Q (M *ᵥ x) = (Cs (Q x).1, A (Q x).2)) ∧
      (∀ C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)),
        (∀ v, C v = (Cs v.1, 0)) →
        spectralRadius ℂ (LinearMap.baseChange ℂ
          (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))) ≤ 1) ∧
      spectralRadius ℂ (LinearMap.baseChange ℂ
        ((A.symm : (Fin u → ℝ) →L[ℝ] (Fin u → ℝ)) : (Fin u → ℝ) →ₗ[ℝ] (Fin u → ℝ))) < 1 := by
  classical
  set T : Module.End ℝ (Fin 3 → ℝ) := Matrix.toLin' M with hT
  set ps : ℝ[X] := ∏ i ∈ Finset.univ.filter (fun i => |lam i| ≤ 1), (X - C (lam i)) with hps
  set pu : ℝ[X] := ∏ i ∈ Finset.univ.filter (fun i => ¬ |lam i| ≤ 1), (X - C (lam i)) with hpu
  have hmul : ps * pu = T.charpoly := by
    rw [hT, Matrix.charpoly_toLin', hchar, hps, hpu]
    exact Finset.prod_filter_mul_prod_filter_not _ _ _
  have hcop : IsCoprime ps pu := by
    apply IsCoprime.prod_left
    intro i hi
    apply IsCoprime.prod_right
    intro j hj
    apply isCoprime_X_sub_C_of_isUnit_sub
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    apply isUnit_iff_ne_zero.mpr
    intro h
    rw [sub_eq_zero] at h
    rw [h] at hi
    exact hj hi
  set Vs := LinearMap.ker (aeval T ps) with hVs
  set Vu := LinearMap.ker (aeval T pu) with hVu
  have hcompl : IsCompl Vs Vu := by
    refine ⟨Polynomial.disjoint_ker_aeval_of_isCoprime T hcop, ?_⟩
    rw [codisjoint_iff, hVs, hVu, Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hcop,
      hmul, LinearMap.aeval_self_charpoly, LinearMap.ker_zero]
  have hinv : ∀ p : ℝ[X], ∀ x ∈ LinearMap.ker (aeval T p), T x ∈ LinearMap.ker (aeval T p) := by
    intro p x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [aeval_intertwine T T T (fun _ => rfl) p x, hx, map_zero]
  have hsI : ∀ x ∈ Vs, T x ∈ Vs := hinv ps
  have huI : ∀ x ∈ Vu, T x ∈ Vu := hinv pu
  set u := Module.finrank ℝ Vu with hudef
  have hdim : Module.finrank ℝ Vs + u = 3 := by
    rw [hudef, Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_fin_fun]
  have es : Vs ≃ₗ[ℝ] (Fin (3 - u) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  have eu : Vu ≃ₗ[ℝ] (Fin u → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
  set P := Submodule.prodEquivOfIsCompl Vs Vu hcompl with hP
  set Ts : Module.End ℝ Vs := T.restrict hsI with hTs
  set Tu : Module.End ℝ Vu := T.restrict huI with hTu
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hne, by simpa [hT] using hx⟩
    exact hdet.ne_zero this
  have hTuinj : Function.Injective Tu := by
    intro a b hab
    apply Subtype.ext
    apply hTinj
    have := congrArg Subtype.val hab
    simpa [hTu] using this
  set Csl : Module.End ℝ (Fin (3 - u) → ℝ) :=
    es.toLinearMap ∘ₗ Ts ∘ₗ es.symm.toLinearMap with hCsl
  set Aul : Module.End ℝ (Fin u → ℝ) := eu.toLinearMap ∘ₗ Tu ∘ₗ eu.symm.toLinearMap with hAul
  have hAinj : Function.Injective Aul := by
    intro a b hab
    simp only [hAul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hab
    exact eu.symm.injective (hTuinj (eu.injective hab))
  set Au := LinearEquiv.ofInjectiveEndo Aul hAinj with hAu
  set Ql := P.symm.trans (es.prodCongr eu) with hQl
  -- the annihilating polynomials of the two blocks
  have hTs_ann : aeval Ts ps = 0 := by
    refine LinearMap.ext fun a => ?_
    apply Subtype.val_injective
    have := aeval_intertwine Ts T Vs.subtype (fun x => rfl) ps a
    simp only [Submodule.subtype_apply] at this
    rw [← this]
    exact a.2
  have hTu_ann : aeval Tu pu = 0 := by
    refine LinearMap.ext fun a => ?_
    apply Subtype.val_injective
    have := aeval_intertwine Tu T Vu.subtype (fun x => rfl) pu a
    simp only [Submodule.subtype_apply] at this
    rw [← this]
    exact a.2
  have hCs_ann : aeval Csl ps = 0 := by
    refine LinearMap.ext fun y => ?_
    have := aeval_intertwine Ts Csl es.toLinearMap (fun x => by simp [hCsl]) ps (es.symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    rw [this, hTs_ann, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  have hAu_ann : aeval (Au : Module.End ℝ (Fin u → ℝ)) pu = 0 := by
    have hAuAul : (Au : Module.End ℝ (Fin u → ℝ)) = Aul := by
      exact LinearMap.ext fun y => by simp [hAu]
    rw [hAuAul]
    refine LinearMap.ext fun y => ?_
    have := aeval_intertwine Tu Aul eu.toLinearMap (fun x => by simp [hAul]) pu (eu.symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    rw [this, hTu_ann, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  refine ⟨u, Ql.toContinuousLinearEquiv, LinearMap.toContinuousLinearMap Csl,
    Au.toContinuousLinearEquiv, ?_, ?_, ?_, ?_⟩
  · -- `u ≥ 1`: an eigenvector for an eigenvalue of modulus greater than one lies in `V_u`
    obtain ⟨i, hi⟩ := hu
    have hev : M.charpoly.eval (lam i) = 0 := by
      rw [hchar, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [Matrix.eval_charpoly] at hev
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hev
    have hMv : T v = lam i • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv
      simp only [hT, Matrix.toLin'_apply]
      rw [← hv, Matrix.scalar_apply]
      ext k
      simp [Matrix.mulVec_diagonal]
    have hvec : Module.End.HasEigenvector T (lam i) v :=
      ⟨Module.End.mem_eigenspace_iff.mpr hMv, hv0⟩
    have hvu : v ∈ Vu := by
      rw [hVu, LinearMap.mem_ker, Module.End.aeval_apply_of_hasEigenvector hvec, hpu, eval_prod]
      rw [Finset.prod_eq_zero (i := i) (by simpa using not_le.mpr hi) (by simp), zero_smul]
    by_contra hlt
    have hu0 : u = 0 := by omega
    have hbot : Vu = ⊥ := Submodule.finrank_eq_zero.mp hu0
    exact hv0 (by simpa [hbot] using hvu)
  · intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := P.surjective x
    have hx : P (a, b) = (a : Fin 3 → ℝ) + b := Submodule.coe_prodEquivOfIsCompl' _ _ hcompl _
    have hTx : M *ᵥ (P (a, b)) = P (Ts a, Tu b) := by
      rw [hx, Submodule.coe_prodEquivOfIsCompl']
      simp [hTs, hTu, hT, Matrix.mulVec_add]
    rw [hTx]
    simp [hQl, hCsl, hAu, hAul]
  · intro C hC
    apply spectralRadius_le_of_aeval _ (ps * X)
    · refine LinearMap.ext fun v => ?_
      rw [aeval_mul, aeval_X, Module.End.mul_apply]
      have hCv : (C : Module.End ℝ _) v = LinearMap.inl ℝ _ _ (Csl v.1) := by
        simp [hC]
      rw [hCv]
      have hint := aeval_intertwine Csl (C : Module.End ℝ _) (LinearMap.inl ℝ _ (Fin 3 → ℝ))
        (fun y => by simp [hC]) ps (Csl v.1)
      rw [hint, hCs_ann]
      simp
    · intro z hz
      rw [Polynomial.map_mul, eval_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · obtain ⟨i, hi, rfl⟩ := eval_map_prod_eq_zero lam z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have : ‖((lam i : ℝ) : ℂ)‖₊ ≤ 1 := by
          rw [← NNReal.coe_le_coe]; simpa [Complex.norm_real] using hi
        exact_mod_cast this
      · simp only [Polynomial.map_X, eval_X] at hz
        simp [hz]
  · apply spectralRadius_inv_lt_one_of_aeval Au pu hAu_ann
    intro z hz
    obtain ⟨i, hi, rfl⟩ := eval_map_prod_eq_zero lam z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    simpa [Complex.norm_real] using hi

end FixedPoints.Helpers.N4NormalSplit
