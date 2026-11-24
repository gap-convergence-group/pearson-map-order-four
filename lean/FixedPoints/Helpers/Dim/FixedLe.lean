import Mathlib
import FixedPoints.Defs
import FixedPoints.SemialgDim
import FixedPoints.Helpers.Dim.Basic
import FixedPoints.Cards.CorankTwo.R_fixed
import FixedPoints.Cards.CorankTwo.exists_of_fixed

open Matrix
open FixedPoints.SemialgDim

namespace FixedPoints.Helpers.Dim

open MeasureTheory

namespace AuxFixedLe



noncomputable def chartS {n : ℕ} (y : Fin n → ℝ) : ℝ := -∑ i, y i
noncomputable def chartQ {n : ℕ} (y : Fin n → ℝ) : ℝ := 1 - ∑ i, y i ^ 2
noncomputable def chartPhi {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  -∑ i, y i ^ 3 - chartS y ^ 3 + (3 / 2 : ℝ) * chartS y * (chartS y ^ 2 - chartQ y)
noncomputable def chartDisc {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  2 * chartQ y - chartS y ^ 2
noncomputable def chartG {n : ℕ} (y : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons ((chartS y + Real.sqrt (chartDisc y)) / 2)
    (Fin.cons ((chartS y - Real.sqrt (chartDisc y)) / 2) y)


lemma chartPhi_cons {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    chartPhi (Fin.cons t y) =
      -3 * t ^ 3 + 3 * chartS y * t ^ 2 +
        (3 / 2 : ℝ) * (chartQ y - chartS y ^ 2) * t + chartPhi y := by
  simp only [chartPhi, chartS, chartQ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

lemma chartPhi_fiber_finite {n : ℕ} (y : Fin n → ℝ) :
    Set.Finite {t : ℝ | chartPhi (Fin.cons t y) = 0} := by
  let p : Polynomial ℝ :=
    Polynomial.C (-3) * Polynomial.X ^ 3 +
      Polynomial.C (3 * chartS y) * Polynomial.X ^ 2 +
      Polynomial.C ((3 / 2 : ℝ) * (chartQ y - chartS y ^ 2)) * Polynomial.X +
      Polynomial.C (chartPhi y)
  have hp : p ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff 3) h
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X,
      Polynomial.coeff_zero] at hcoeff
    norm_num at hcoeff
  have heval (t : ℝ) : p.eval t = chartPhi (Fin.cons t y) := by
    simp [p, chartPhi_cons]
  simpa only [Polynomial.IsRoot, heval] using Polynomial.finite_setOfPred_isRoot hp

lemma chartPhi_continuous (n : ℕ) : Continuous (@chartPhi n) := by
  unfold chartPhi chartS chartQ
  fun_prop

theorem chartPhi_null (n : ℕ) :
    volume {y : Fin (n + 1) → ℝ | chartPhi y = 0} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hs : MeasurableSet {y : Fin (n + 1) → ℝ | chartPhi y = 0} :=
    (isClosed_eq (chartPhi_continuous (n + 1)) continuous_const).measurableSet
  rw [← he.measure_preimage hs.nullMeasurableSet]
  change (volume.prod volume) (e.symm ⁻¹' {y | chartPhi y = 0}) = 0
  rw [Measure.prod_apply_symm (e.symm.measurable hs)]
  have hf (y : Fin n → ℝ) :
      volume ((fun t : ℝ => (t, y)) ⁻¹' (e.symm ⁻¹' {y | chartPhi y = 0})) = 0 := by
    have hset : (fun t : ℝ => (t, y)) ⁻¹' (e.symm ⁻¹' {y | chartPhi y = 0}) =
        {t : ℝ | chartPhi (Fin.cons t y) = 0} := by
      ext t
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero']
    rw [hset]
    exact (chartPhi_fiber_finite y).measure_zero volume
  simp only [hf, lintegral_zero]



theorem corankTwo_den_pos {p : ℕ} (hp : 3 ≤ p) (v : Fin p → ℝ) :
    0 < 4 * (p : ℝ) + p * CorankTwo.μ4 v - 9 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : 0 ≤ CorankTwo.μ4 v := by
    unfold CorankTwo.μ4
    exact Finset.sum_nonneg fun i _ => by positivity
  have hpm : 0 ≤ (p : ℝ) * CorankTwo.μ4 v := mul_nonneg (Nat.cast_nonneg p) hm
  linarith

theorem differentiable_corankTwo_mu4 {p : ℕ} :
    Differentiable ℝ (CorankTwo.μ4 : (Fin p → ℝ) → ℝ) := by
  unfold CorankTwo.μ4
  fun_prop

theorem differentiable_corankTwo_alpha {p : ℕ} (hp : 3 ≤ p) :
    Differentiable ℝ (CorankTwo.α : (Fin p → ℝ) → ℝ) := by
  intro v
  unfold CorankTwo.α
  simp only [div_eq_mul_inv]
  apply DifferentiableAt.mul (differentiableAt_const _)
  apply DifferentiableAt.inv
  · exact ((differentiableAt_const _).add
      ((differentiableAt_const _).mul (differentiable_corankTwo_mu4 v))).sub
      (differentiableAt_const _)
  · exact ne_of_gt (corankTwo_den_pos hp v)

theorem differentiable_corankTwo_R {p : ℕ} (hp : 3 ≤ p) :
    Differentiable ℝ (CorankTwo.R : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  simp only [CorankTwo.R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, div_eq_mul_inv]
  apply (differentiable_corankTwo_alpha hp).mul
  exact (((differentiable_const _).sub
    ((differentiable_apply i).mul (differentiable_apply j))).add
    ((differentiable_const _).mul
      (((differentiable_apply i).pow 2 |>.mul (differentiable_const _)).add
        ((differentiable_const _).mul ((differentiable_apply j).pow 2))))).add
    (((differentiable_corankTwo_mu4.mul_const (4 : ℝ)⁻¹).sub (differentiable_const _)).mul
      (differentiable_const _))

theorem differentiable_coordProj_R {p d : ℕ} (hp : 3 ≤ p)
    (e : Fin d ↪ Fin p × Fin p) :
    Differentiable ℝ (fun v => coordProj e (matVec (CorankTwo.R v))) := by
  rw [differentiable_pi]
  intro i
  exact ((differentiable_pi.mp (differentiable_pi.mp
    (differentiable_corankTwo_R hp) (e i).1)) (e i).2)

theorem differentiable_chartS {n : ℕ} :
    Differentiable ℝ (@chartS n) := by
  unfold chartS
  fun_prop

theorem differentiable_chartQ {n : ℕ} :
    Differentiable ℝ (@chartQ n) := by
  unfold chartQ
  fun_prop

theorem differentiable_chartDisc {n : ℕ} :
    Differentiable ℝ (@chartDisc n) :=
  (differentiable_chartQ.const_mul 2).sub (differentiable_chartS.pow 2)

theorem differentiableAt_chartG {n : ℕ} {y : Fin n → ℝ}
    (hy : 0 < chartDisc y) : DifferentiableAt ℝ chartG y := by
  have hsqrt := (differentiable_chartDisc y).sqrt (ne_of_gt hy)
  unfold chartG
  simp only [div_eq_mul_inv]
  exact (((differentiable_chartS y).add hsqrt).mul_const (2 : ℝ)⁻¹).finCons
      ((((differentiable_chartS y).sub hsqrt).mul_const (2 : ℝ)⁻¹).finCons
        differentiableAt_id)

theorem differentiableAt_chartG_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 3)))
    {y : Fin (n + 1) → ℝ} (hy : 0 < chartDisc y) :
    DifferentiableAt ℝ (fun z i => chartG z (σ i)) y := by
  rw [differentiableAt_pi]
  intro i
  exact differentiableAt_pi.mp (differentiableAt_chartG hy) (σ i)

theorem differentiableAt_coordProj_R_chartG {n d : ℕ}
    (e : Fin d ↪ Fin (n + 3) × Fin (n + 3))
    (σ : Equiv.Perm (Fin (n + 3)))
    {y : Fin (n + 1) → ℝ} (hy : 0 < chartDisc y) :
    DifferentiableAt ℝ
      (fun z => coordProj e (matVec (CorankTwo.R (fun i => chartG z (σ i))))) y := by
  exact (differentiable_coordProj_R (by omega) e _).comp y
    (differentiableAt_chartG_perm σ hy)


lemma admissible_perm {p : ℕ} {v : Fin p → ℝ} (hv : CorankTwo.Admissible v)
    (σ : Equiv.Perm (Fin p)) : CorankTwo.Admissible (fun i => v (σ i)) := by
  rcases hv with ⟨h₁, h₂, h₃⟩
  exact ⟨(Equiv.sum_comp σ v).trans h₁, (Equiv.sum_comp σ (fun i => v i ^ 2)).trans h₂,
    (Equiv.sum_comp σ (fun i => v i ^ 3)).trans h₃⟩

lemma admissible_exists_lt {p : ℕ} (hp : 0 < p) {v : Fin p → ℝ}
    (hv : CorankTwo.Admissible v) : ∃ a b, v b < v a := by
  classical
  by_contra h
  push Not at h
  have hc : ∀ i j, v i = v j := fun i j => le_antisymm (h i j) (h j i)
  let i : Fin p := ⟨0, hp⟩
  have h₁ : (p : ℝ) * v i = 0 := by simpa [fun j => hc j i] using hv.1
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hz : v i = 0 := (mul_eq_zero.mp h₁).resolve_left hp'
  have : (0 : ℝ) = 1 := by simpa [fun j => hc j i, hz] using hv.2.1
  norm_num at this

lemma perm_first_two {n : ℕ} {a b : Fin (n + 3)} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin (n + 3)), σ 0 = a ∧ σ 1 = b := by
  classical
  let f : Fin 2 → Fin (n + 3) := fun i => ⟨i.val, by omega⟩
  let g : Fin 2 → Fin (n + 3) := ![a, b]
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun k : Fin (n + 3) => k.val) hij
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨σ, by simpa [f, g] using hσ 0, by simpa [f, g] using hσ 1⟩

lemma admissible_chart_first {n : ℕ} (v : Fin (n + 3) → ℝ)
    (hv : CorankTwo.Admissible v) (hlt : v 1 < v 0) :
    ∃ y : Fin (n + 1) → ℝ,
      0 < chartDisc y ∧ chartPhi y = 0 ∧ chartG y = v := by
  let y : Fin (n + 1) → ℝ := fun i => v i.succ.succ
  have h₁ : v 0 + v 1 + ∑ i, y i = 0 := by
    simpa [Fin.sum_univ_succ, y, add_assoc] using hv.1
  have h₂ : v 0 ^ 2 + v 1 ^ 2 + ∑ i, y i ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, y, add_assoc] using hv.2.1
  have h₃ : v 0 ^ 3 + v 1 ^ 3 + ∑ i, y i ^ 3 = 0 := by
    simpa [Fin.sum_univ_succ, y, add_assoc] using hv.2.2
  have hs : chartS y = v 0 + v 1 := by dsimp [chartS]; linarith
  have hq : chartQ y = v 0 ^ 2 + v 1 ^ 2 := by dsimp [chartQ]; linarith
  have hd : chartDisc y = (v 0 - v 1) ^ 2 := by rw [chartDisc, hs, hq]; ring
  have hsqrt : Real.sqrt (chartDisc y) = v 0 - v 1 := by
    rw [hd, Real.sqrt_sq (sub_nonneg.mpr hlt.le)]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hd]
    exact sq_pos_of_pos (sub_pos.mpr hlt)
  · dsimp [chartPhi]
    rw [hs, hq]
    nlinarith [h₃]
  · funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp only [chartG, Fin.cons_zero, hs, hsqrt]
      ring
    · simp only [chartG, Fin.cons_succ, Fin.cons_zero, hs, hsqrt]
      change (v 0 + v 1 - (v 0 - v 1)) / 2 = v 1
      ring
    · rfl

lemma admissible_chart_cover {n : ℕ} (v : Fin (n + 3) → ℝ)
    (hv : CorankTwo.Admissible v) :
    ∃ (σ : Equiv.Perm (Fin (n + 3))) (y : Fin (n + 1) → ℝ),
      0 < chartDisc y ∧ chartPhi y = 0 ∧ (fun i => chartG y (σ i)) = v := by
  obtain ⟨a, b, hab⟩ := admissible_exists_lt (by omega) hv
  have hne : a ≠ b := by intro h; simp [h] at hab
  obtain ⟨σ, hσ₀, hσ₁⟩ := perm_first_two hne
  obtain ⟨y, hd, hphi, hy⟩ := admissible_chart_first (fun i => v (σ i))
    (admissible_perm hv σ) (by simpa [hσ₀, hσ₁] using hab)
  refine ⟨σ.symm, y, hd, hphi, ?_⟩
  funext i
  simpa using congrFun hy (σ.symm i)


lemma projected_paramSet_null (n : ℕ)
    (e : Fin (n + 1) ↪ Fin (n + 3) × Fin (n + 3)) :
    volume ((fun v => coordProj e (matVec (CorankTwo.R v))) '' paramSet (n + 3)) = 0 := by
  classical
  let N : Set (Fin (n + 1) → ℝ) := {y | 0 < chartDisc y ∧ chartPhi y = 0}
  let F (σ : Equiv.Perm (Fin (n + 3))) (y : Fin (n + 1) → ℝ) :=
    coordProj e (matVec (CorankTwo.R (fun i => chartG y (σ i))))
  have hN : volume N = 0 :=
    measure_mono_null (fun _ hy => hy.2) (chartPhi_null n)
  have hF (σ : Equiv.Perm (Fin (n + 3))) : volume (F σ '' N) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun y hy => (differentiableAt_coordProj_R_chartG e σ hy.1).differentiableWithinAt) hN
  have hsub : (fun v => coordProj e (matVec (CorankTwo.R v))) '' paramSet (n + 3) ⊆
      ⋃ σ : Equiv.Perm (Fin (n + 3)), F σ '' N := by
    rintro x ⟨v, hv, rfl⟩
    obtain ⟨σ, y, hd, hphi, heq⟩ := admissible_chart_cover v hv
    apply Set.mem_iUnion.mpr
    refine ⟨σ, y, ⟨hd, hphi⟩, ?_⟩
    change coordProj e (matVec (CorankTwo.R (fun i => chartG y (σ i)))) = _
    rw [heq]
  exact measure_mono_null hsub (measure_iUnion_null hF)

lemma projected_fixedSet_null (n : ℕ)
    (e : Fin (n + 1) ↪ Fin (n + 3) × Fin (n + 3)) :
    volume (coordProj e '' fixedSet (n + 3)) = 0 := by
  apply measure_mono_null _ (projected_paramSet_null n e)
  rintro x ⟨w, ⟨S, ⟨hS, heq, hrank⟩, rfl⟩, rfl⟩
  obtain ⟨v, hv, rfl⟩ := CorankTwo.exists_of_fixed (by omega) S hS hrank heq
  exact ⟨v, hv, rfl⟩

end AuxFixedLe

open AuxFixedLe


/-- The equal-length rank-`(p-2)` fixed points have coordinate dimension at most `p - 3`. -/
theorem fixedSet_dim_le (p : ℕ) (hp : 3 ≤ p) : coordDim (fixedSet p) ≤ p - 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by omega⟩
  have h : coordDim (fixedSet (n + 3)) ≤ n := by
    apply coordDim_le
    intro e
    exact Measure.interior_eq_empty_of_null (projected_fixedSet_null n e)
  simpa using h


end FixedPoints.Helpers.Dim
