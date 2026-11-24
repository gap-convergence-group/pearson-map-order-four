import FixedPoints.Helpers.N4.NormalSplit

/-!
# Counting the expanding directions when the eigenvalues are `1, 1, 2`

Linear algebra for the card `retained_rank_three_part_few_parameters` (72db), manuscript
`global_convergence_n4` L4216: at the square endpoint of `𝒞` the matrix `A₂` has
characteristic polynomial `(X - 1)² (X - 2)`. If `Q` splits `A₂` into `C_s ⊕ A` with
`ρ(C) ≤ 1` for `C (s, e) = (C_s s, 0)` and `ρ(A⁻¹) < 1` (the splitting of card 72d6), then `u = 1`.

* `ofReal_mem_spectrum_baseChange`: a real eigenvalue lies in the spectrum of the
  complexification (through the characteristic polynomial, `LinearMap.charpoly_baseChange`).
* `u_eq_one_of_charpoly`: Cayley–Hamilton gives `(A - 1)² (A - 2) = 0` and
  `(C_s - 1)² (C_s - 2) = 0` (`aeval_intertwine`). `A` has no eigenvalue `1` (`ρ(A⁻¹) < 1`), so
  `A = 2`; `C_s` has no eigenvalue `2` (`ρ(C) ≤ 1`), so `C_s - 1` is nilpotent and
  `tr C_s = 3 - u`. Then `4 = tr A₂ = tr C_s + tr A = (3 - u) + 2 u`, so `u = 1`.
-/

open Polynomial Matrix
open scoped ENNReal NNReal

namespace FixedPoints.Helpers.N4SplitCount

open FixedPoints.Helpers.N4NormalSplit

/-- A real eigenvalue of `f` lies in the spectrum of the complexification of `f`. -/
lemma ofReal_mem_spectrum_baseChange {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] V) (μ : ℝ) (v : V) (hv : v ≠ 0) (h : f v = μ • v) :
    (μ : ℂ) ∈ spectrum ℂ (f.baseChange ℂ) := by
  have hev : Module.End.HasEigenvalue f μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly] at hev
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, LinearMap.charpoly_baseChange]
  simpa using hev.map (f := algebraMap ℝ ℂ)

/-- Points of the spectrum are bounded by the spectral radius. -/
lemma nnnorm_le_spectralRadius {V : Type*} [AddCommGroup V] [Module ℂ V] (a : Module.End ℂ V)
    (k : ℂ) (hk : k ∈ spectrum ℂ a) : (‖k‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ a := by
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ a) => (‖k‖₊ : ℝ≥0∞)) k hk

/-- The polynomial `(X - 1)² (X - 2)` evaluated at an endomorphism. -/
lemma aeval_p {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Module.End ℝ V) :
    aeval f ((X - C (1 : ℝ)) ^ 2 * (X - C 2)) = (f - 1) ^ 2 * (f - 2) := by
  simp only [map_mul, map_pow, map_sub, aeval_X, map_one, map_ofNat]

lemma u_eq_one_of_charpoly (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hchar : M.charpoly = (X - C (1 : ℝ)) ^ 2 * (X - C 2)) (u : ℕ)
    (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
    (Cs : (Fin (3 - u) → ℝ) →L[ℝ] (Fin (3 - u) → ℝ)) (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
    (Cm : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))
    (hQ : ∀ x : Fin 3 → ℝ, Q (M *ᵥ x) = (Cs (Q x).1, A (Q x).2))
    (hC : ∀ v, Cm v = (Cs v.1, 0))
    (hρC : spectralRadius ℂ (LinearMap.baseChange ℂ
      (Cm : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))) ≤ 1)
    (hρA : spectralRadius ℂ (LinearMap.baseChange ℂ
      ((A.symm : (Fin u → ℝ) →L[ℝ] (Fin u → ℝ)) : (Fin u → ℝ) →ₗ[ℝ] (Fin u → ℝ))) < 1) :
    u = 1 := by
  classical
  set T : Module.End ℝ (Fin 3 → ℝ) := Matrix.toLin' M with hT
  set cs : Module.End ℝ (Fin (3 - u) → ℝ) := (Cs : (Fin (3 - u) → ℝ) →ₗ[ℝ] (Fin (3 - u) → ℝ))
    with hcs
  set a : Module.End ℝ (Fin u → ℝ) := (A : (Fin u → ℝ) →ₗ[ℝ] (Fin u → ℝ)) with ha
  set b : Module.End ℝ ((Fin (3 - u) → ℝ) × (Fin u → ℝ)) := LinearMap.prodMap cs a with hb
  -- Cayley–Hamilton, transported by `Q`
  have hTp : aeval T M.charpoly = 0 := by
    rw [hT, ← Matrix.charpoly_toLin']
    exact LinearMap.aeval_self_charpoly _
  have hbQ : ∀ x, b ((Q : (Fin 3 → ℝ) →ₗ[ℝ] _) x) = (Q : (Fin 3 → ℝ) →ₗ[ℝ] _) (T x) := by
    intro x
    simp only [hb, hcs, ha, hT, LinearMap.prodMap_apply, ContinuousLinearMap.coe_coe,
      LinearEquiv.coe_coe, Matrix.toLin'_apply]
    exact (hQ x).symm
  have hbp : aeval b M.charpoly = 0 := by
    refine LinearMap.ext fun z => ?_
    have h1 := aeval_intertwine T b (Q : (Fin 3 → ℝ) →ₗ[ℝ] _) hbQ M.charpoly (Q.symm z)
    rw [hTp] at h1
    simpa using h1
  have hcsp : aeval cs M.charpoly = 0 := by
    refine LinearMap.ext fun s => ?_
    have hin : ∀ s, b (LinearMap.inl ℝ _ _ s) = LinearMap.inl ℝ _ _ (cs s) := by
      intro s; simp [hb]
    have h1 := aeval_intertwine cs b (LinearMap.inl ℝ _ (Fin u → ℝ)) hin M.charpoly s
    rw [hbp] at h1
    have := congrArg Prod.fst h1
    simpa using this.symm
  have hap : aeval a M.charpoly = 0 := by
    refine LinearMap.ext fun y => ?_
    have hin : ∀ y, b (LinearMap.inr ℝ (Fin (3 - u) → ℝ) _ y) =
        LinearMap.inr ℝ (Fin (3 - u) → ℝ) _ (a y) := by
      intro y; simp [hb]
    have h1 := aeval_intertwine a b (LinearMap.inr ℝ (Fin (3 - u) → ℝ) _) hin M.charpoly y
    rw [hbp] at h1
    have := congrArg Prod.snd h1
    simpa using this.symm
  rw [hchar, aeval_p] at hcsp hap
  -- `A` has no eigenvalue `1`
  have hA1 : ∀ y, a y = y → y = 0 := by
    intro y hy
    by_contra hne
    have hsy : (A.symm : (Fin u → ℝ) →L[ℝ] (Fin u → ℝ)) y = (1 : ℝ) • y := by
      rw [one_smul]
      have : A y = y := hy
      simp only [ContinuousLinearEquiv.coe_coe]
      conv_lhs => rw [← this]
      exact A.symm_apply_apply y
    have hmem := ofReal_mem_spectrum_baseChange _ 1 y hne hsy
    have := nnnorm_le_spectralRadius _ _ hmem
    rw [Complex.ofReal_one, nnnorm_one, ENNReal.coe_one] at this
    exact absurd (lt_of_le_of_lt this hρA) (lt_irrefl _)
  -- `C_s` has no eigenvalue `2`
  have hC2 : ∀ s, cs s = (2 : ℝ) • s → s = 0 := by
    intro s hs
    by_contra hne
    have hev : (Cm : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] _) (s, (0 : Fin 3 → ℝ)) =
        (2 : ℝ) • (s, (0 : Fin 3 → ℝ)) := by
      simp only [ContinuousLinearMap.coe_coe, hC]
      have : Cs s = (2 : ℝ) • s := hs
      rw [this, Prod.smul_mk, smul_zero]
    have hne' : ((s, (0 : Fin 3 → ℝ)) : (Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) ≠ 0 := by
      intro h; exact hne (congrArg Prod.fst h)
    have hmem := ofReal_mem_spectrum_baseChange _ 2 _ hne' hev
    have := nnnorm_le_spectralRadius _ _ hmem
    have h2 : ((‖((2 : ℝ) : ℂ)‖₊ : ℝ≥0∞)) = 2 := by
      have : ‖((2 : ℝ) : ℂ)‖₊ = 2 := by
        ext; simp
      rw [this]; rfl
    rw [h2] at this
    have := this.trans hρC
    norm_num at this
  -- the scalar `2` as an endomorphism
  have htwo : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (v : V),
      (2 : Module.End ℝ V) v = (2 : ℝ) • v := by
    intro V _ _ v
    rw [show (2 : Module.End ℝ V) = algebraMap ℝ (Module.End ℝ V) 2 from (map_ofNat _ 2).symm,
      Module.algebraMap_end_apply]
  have hA1' : ∀ v, (a - 1) v = 0 → v = 0 := fun v hv =>
    hA1 v (by rwa [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv)
  have hC2' : ∀ v, (cs - 2) v = 0 → v = 0 := fun v hv =>
    hC2 v (by rwa [LinearMap.sub_apply, sub_eq_zero, htwo] at hv)
  -- `A = 2`
  have ha2 : a = 2 := by
    rw [← sub_eq_zero]
    refine LinearMap.ext fun y => ?_
    have h0 := congrArg (fun f : Module.End ℝ (Fin u → ℝ) => f y) hap
    simp only [pow_two, Module.End.mul_apply, LinearMap.zero_apply] at h0
    rw [LinearMap.zero_apply]
    exact hA1' _ (hA1' _ h0)
  -- `(C_s - 1)² = 0`
  have hcs1 : (cs - 1) ^ 2 = 0 := by
    refine LinearMap.ext fun s => ?_
    have hcX : Commute cs ((cs - 1) ^ 2) :=
      ((Commute.refl cs).sub_right (Commute.one_right cs)).pow_right 2
    have hcomm : (cs - 1) ^ 2 * (cs - 2) = (cs - 2) * (cs - 1) ^ 2 :=
      (hcX.sub_left (Commute.ofNat_left 2 _)).eq.symm
    have h0 := congrArg (fun f : Module.End ℝ (Fin (3 - u) → ℝ) => f s) hcsp
    simp only [hcomm, Module.End.mul_apply, LinearMap.zero_apply] at h0
    rw [LinearMap.zero_apply]
    exact hC2' _ h0
  -- traces
  have htrM : LinearMap.trace ℝ _ T = 4 := by
    rw [hT, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin',
      Matrix.trace_eq_neg_charpoly_coeff, hchar]
    simp only [Fintype.card_fin]
    have : (X - C (1 : ℝ)) ^ 2 * (X - C 2) = X ^ 3 - C 4 * X ^ 2 + C 5 * X - C 2 := by
      simp only [map_one, map_ofNat]; ring
    rw [this]
    simp
  have hconj : (Q.toLinearEquiv).conj T = b := by
    refine LinearMap.ext fun z => ?_
    rw [LinearEquiv.conj_apply_apply]
    have h := hbQ (Q.symm z)
    simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply] at h ⊢
    exact h.symm
  have htrb : LinearMap.trace ℝ _ b = LinearMap.trace ℝ _ cs + LinearMap.trace ℝ _ a := by
    rw [hb, LinearMap.trace_prodMap']
  have htra : LinearMap.trace ℝ _ a = 2 * (u : ℝ) := by
    rw [ha2, ← one_add_one_eq_two, map_add, LinearMap.trace_one, Module.finrank_fin_fun]
    ring
  have htrcs : LinearMap.trace ℝ _ cs = ((3 - u : ℕ) : ℝ) := by
    have hnil : IsNilpotent (cs - 1) := ⟨2, hcs1⟩
    have h0 := (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    rw [map_sub, LinearMap.trace_one, Module.finrank_fin_fun, sub_eq_zero] at h0
    exact h0
  have hdim : (3 - u) + u = 3 := by
    have := Q.toLinearEquiv.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at this
    omega
  have htot : (4 : ℝ) = ((3 - u : ℕ) : ℝ) + 2 * (u : ℝ) := by
    rw [← htrM, ← htrcs, ← htra, ← htrb, ← hconj, LinearMap.trace_conj']
  have hnat : 4 = (3 - u) + 2 * u := by exact_mod_cast htot
  omega

end FixedPoints.Helpers.N4SplitCount
