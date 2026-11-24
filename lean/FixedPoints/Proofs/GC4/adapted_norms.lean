import FixedPoints.Base

/-! Proof of card `adapted_norms` (01a2067e-72d7). -/

open Filter Topology Matrix
open scoped Matrix.Norms.Operator

namespace FixedPoints.Proofs.GC4.adapted_norms

/-- A truncated weighted sum `q v = ∑_{k<N} c⁻ᵏ ‖Mᵏ v‖` is a norm-dominating seminorm in which
`M` contracts by `c`, provided `‖M^N‖ ≤ c^N` for some `N ≥ 1`. -/
private lemma matrix_step {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : ‖M ^ N‖ ≤ c ^ N) :
    ∃ q : Seminorm ℝ (Fin n → ℝ), (∀ v, ‖v‖ ≤ q v) ∧ ∀ v, q (M *ᵥ v) ≤ c * q v := by
  have hck : ∀ k : ℕ, 0 ≤ (c ^ k)⁻¹ := fun k => inv_nonneg.2 (pow_nonneg hc.le k)
  let f : (Fin n → ℝ) → ℝ := fun v => ∑ k ∈ Finset.range N, (c ^ k)⁻¹ * ‖(M ^ k) *ᵥ v‖
  let q : Seminorm ℝ (Fin n → ℝ) := Seminorm.of f
    (fun u w => by
      simp only [f]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Matrix.mulVec_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hck k))
    (fun a v => by
      simp only [f]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, norm_smul, mul_left_comm])
  have hq : ∀ v, q v = f v := fun v => rfl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  refine ⟨q, fun v => ?_, fun v => ?_⟩
  · rw [hq]
    simp only [f]
    rw [Finset.sum_range_succ']
    have h0 : 0 ≤ ∑ k ∈ Finset.range m, (c ^ (k + 1))⁻¹ * ‖(M ^ (k + 1)) *ᵥ v‖ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hck _) (norm_nonneg _)
    simp only [pow_zero, inv_one, one_mul, Matrix.one_mulVec]
    linarith
  · rw [hq, hq]
    simp only [f]
    rw [Finset.sum_range_succ, Finset.mul_sum, Finset.sum_range_succ']
    have hterm : ∀ k ∈ Finset.range m, (c ^ k)⁻¹ * ‖(M ^ k) *ᵥ (M *ᵥ v)‖ =
        c * ((c ^ (k + 1))⁻¹ * ‖(M ^ (k + 1)) *ᵥ v‖) := by
      intro k _
      rw [Matrix.mulVec_mulVec, ← pow_succ, pow_succ c k, mul_inv, ← mul_assoc,
        mul_comm c, mul_assoc _ c⁻¹ c, inv_mul_cancel₀ hc.ne', mul_one]
    rw [Finset.sum_congr rfl hterm]
    have hlast : ‖(M ^ m) *ᵥ (M *ᵥ v)‖ ≤ c ^ (m + 1) * ‖v‖ := by
      rw [Matrix.mulVec_mulVec, ← pow_succ]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
    have hlast' : (c ^ m)⁻¹ * ‖(M ^ m) *ᵥ (M *ᵥ v)‖ ≤ c * ‖v‖ := by
      calc (c ^ m)⁻¹ * ‖(M ^ m) *ᵥ (M *ᵥ v)‖ ≤ (c ^ m)⁻¹ * (c ^ (m + 1) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hlast (hck m)
        _ = c * ‖v‖ := by
            rw [pow_succ, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos hc m).ne', one_mul]
    simp only [pow_zero, inv_one, one_mul, Matrix.one_mulVec]
    linarith

/-- Complexifying a real matrix preserves its `L^∞` operator norm. -/
private lemma norm_map_algebraMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A.map (algebraMap ℝ ℂ)‖ = ‖A‖ := by
  simp [Matrix.linfty_opNorm_def]

/-- Gelfand's formula gives a power `N ≥ 1` with `‖M^N‖ ≤ c^N`. -/
private lemma exists_pow_norm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {c : ℝ}
    (h : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < ENNReal.ofReal c) :
    ∃ N, 1 ≤ N ∧ ‖M ^ N‖ ≤ c ^ N := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
  set Mc := M.map (algebraMap ℝ ℂ)
  have hG := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius Mc
  have hev := (hG.eventually (gt_mem_nhds h)).and (eventually_ge_atTop 1)
  obtain ⟨N, hlt, hN1⟩ := hev.exists
  refine ⟨N, hN1, ?_⟩
  have hlt' : ‖Mc ^ N‖ ^ (1 / N : ℝ) < c := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1
  have hpow : Mc ^ N = (M ^ N).map (algebraMap ℝ ℂ) := by
    simp only [Mc]
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]
  have hNne : (N : ℕ) ≠ 0 := by omega
  have key : ‖Mc ^ N‖ = (‖Mc ^ N‖ ^ (1 / N : ℝ)) ^ N := by
    rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hNne]
  rw [← norm_map_algebraMap, ← hpow, key]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hlt'.le N

/-- The spectral radius of the complexification equals that of the complexified matrix. -/
private lemma spectralRadius_baseChange_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (C : V →ₗ[ℝ] V) (b : Module.Basis (Fin n) ℝ V) :
    spectralRadius ℂ (C.baseChange ℂ) =
      spectralRadius ℂ ((LinearMap.toMatrix b b C).map (algebraMap ℝ ℂ)) := by
  have hm : LinearMap.toMatrixAlgEquiv (Algebra.TensorProduct.basis ℂ b) (C.baseChange ℂ) =
      (LinearMap.toMatrix b b C).map (algebraMap ℝ ℂ) := by
    rw [← LinearMap.toMatrix_baseChange]
    ext i j
    simp [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  unfold spectralRadius
  rw [← hm, quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero,
    AlgEquiv.spectrum_eq]

private lemma core {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (C : V →ₗ[ℝ] V) (γ : ℝ) (h : spectralRadius ℂ (C.baseChange ℂ) < ENNReal.ofReal γ) :
    ∃ p : Seminorm ℝ V, (∀ x, p x = 0 → x = 0) ∧ ∃ c : ℝ, c < γ ∧ ∀ x, p (C x) ≤ c * p x := by
  obtain ⟨c, -, hρc, hcγ⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hc : 0 < c := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hρc)
  have hcγ' : c < γ := (ENNReal.ofReal_lt_ofReal_iff'.1 hcγ).1
  let b := Module.finBasis ℝ V
  rw [spectralRadius_baseChange_eq C b] at hρc
  obtain ⟨N, hN1, hN⟩ := exists_pow_norm_le _ hρc
  obtain ⟨q, hq1, hq2⟩ := matrix_step _ hc hN1 hN
  have hrep : ∀ x, b.equivFun (C x) = LinearMap.toMatrix b b C *ᵥ b.equivFun x := by
    intro x
    simp only [Module.Basis.equivFun_apply]
    exact (LinearMap.toMatrix_mulVec_repr b b C x).symm
  refine ⟨q.comp b.equivFun.toLinearMap, fun x hx => ?_, c, hcγ', fun x => ?_⟩
  · have h1 : ‖b.equivFun x‖ ≤ 0 := by
      have := hq1 (b.equivFun x)
      simp only [Seminorm.comp_apply, LinearEquiv.coe_coe] at hx
      linarith
    have h2 : b.equivFun x = 0 := norm_le_zero_iff.1 h1
    exact b.equivFun.map_eq_zero_iff.1 h2
  · simp only [Seminorm.comp_apply, LinearEquiv.coe_coe]
    rw [hrep]
    exact hq2 _

theorem solution :
    ∀ {V : Type _} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (C : V →ₗ[ℝ] V) (γ : ℝ),
      spectralRadius ℂ (C.baseChange ℂ) < ENNReal.ofReal γ →
        (∃ p : Seminorm ℝ V, (∀ x, p x = 0 → x = 0) ∧
            ∃ c : ℝ, c < γ ∧ ∀ x, p (C x) ≤ c * p x) ∧
        ∀ {Y : Type _} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
          (A : Y ≃ₗ[ℝ] Y),
          spectralRadius ℂ ((A.symm : Y →ₗ[ℝ] Y).baseChange ℂ) < ENNReal.ofReal γ⁻¹ →
            ∃ p : Seminorm ℝ Y, (∀ y, p y = 0 → y = 0) ∧
              ∃ c : ℝ, c < γ⁻¹ ∧ ∀ y, p (A.symm y) ≤ c * p y := by
  intro V _ _ _ C γ h
  refine ⟨core C γ h, ?_⟩
  intro Y _ _ _ A hA
  exact core _ _ hA

end FixedPoints.Proofs.GC4.adapted_norms
