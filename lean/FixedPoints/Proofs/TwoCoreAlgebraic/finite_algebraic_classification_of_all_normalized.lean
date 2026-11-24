import FixedPoints.Defs
import FixedPoints.TwoCore
import FixedPoints.Cards.EqualWeightMerging.finiteness_of_repeated_weight_order_three
open FixedPoints.TwoCoreAlgebraic
namespace FixedPoints.Proofs.TwoCoreAlgebraic.finite_algebraic_classification_of_all_normalized

open Matrix
open TwoCore
set_option maxHeartbeats 1600000

lemma coefficients (p : ℕ) (t : Fin 2 → ℝ) (hp : 0 < p)
    (h0 : 0 < t 0) (h1 : 0 < t 1) (hs : t 0 + t 1 < (p : ℝ)) :
    0 < Core.eps p t ∧ 0 < kappa1 p t ∧ 0 < kappa2 p t ∧
    0 ≤ A p t * B p t ∧
    (1 - A p t) * (1 - B p t) = Core.eps p t + A p t * B p t := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have he : Core.eps p t = 1 - A p t - B p t := by
    simp only [Core.eps, Fin.sum_univ_two, A, B]
    ring
  have ha : 0 < A p t := div_pos h0 hp'
  have hb : 0 < B p t := div_pos h1 hp'
  have hab : A p t + B p t < 1 := by
    rw [A, B, ← add_div, div_lt_one hp']
    exact hs
  have hep : 0 < Core.eps p t := by rw [he]; linarith
  refine ⟨hep, div_pos (by linarith) hep, div_pos (by linarith) hep,
    (mul_pos ha hb).le, ?_⟩
  rw [he]
  ring

lemma kernel_entries (p : ℕ) (t : Fin 2 → ℝ) (hp : 0 < p)
    (h0 : 0 < t 0) (h1 : 0 < t 1) :
    Core.K0 p t = !![1 - A p t, -Real.sqrt (A p t * B p t);
      -Real.sqrt (A p t * B p t), 1 - B p t] := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hoff : Real.sqrt (A p t * B p t) =
      Real.sqrt (t 0) * Real.sqrt (t 1) / (p : ℝ) := by
    rw [A, B, div_mul_div_comm, Real.sqrt_div (mul_nonneg h0.le h1.le),
      Real.sqrt_mul h0.le, ← pow_two, Real.sqrt_sq hp'.le]
  rw [hoff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Core.K0, Core.K, Matrix.vecMulVec, Core.q, A, B,
      Real.mul_self_sqrt h0.le, Real.mul_self_sqrt h1.le,
      mul_comm, div_eq_mul_inv]

section Parameters
variable (p : ℕ) (t : Fin 2 → ℝ) (hp : 0 < p)
    (ht0 : 0 < t 0) (ht1 : 0 < t 1) (hsum : t 0 + t 1 < (p : ℝ))

include ht0 ht1 hsum

lemma core_spec (α : Fin 2 → ℝ) (hα : ∀ i, 0 < α i) :
    (Core.G (Core.K0 p t) α).PosDef ∧
      Core.G (Core.K0 p t) α * Core.K0 p t * Core.G (Core.K0 p t) α =
        Core.E α * Core.G (Core.K0 p t) α * Core.E α := by
  have ht : ∀ i, 0 < t i := by simpa only [Fin.forall_fin_two] using And.intro ht0 ht1
  have hs : ∑ i, t i < (p : ℝ) := by simpa only [Fin.sum_univ_two] using hsum
  exact FixedPoints.Proofs.Core.deficit_formula.core_spec _ _
    (FixedPoints.Proofs.Core.deficit_formula.kernel_pd t ht hs) hα

include hp

lemma cp_scalar (z w x y d : ℝ) (hz : 0 < z) (hx : 0 < x) (ht : 0 < d)
    (hd : (x*d-y^2)*(Core.eps p t) = z^2)
    (hu : (1+w)*x = (kappa1 p t)*z^2)
    (hv : (z^2+w)*d = (kappa2 p t)*z^2)
    (hq : (z^2-z+1+w)*y = Real.sqrt ((A p t)*(B p t))/(Core.eps p t)*z^2) :
    0 ≤ w ∧ (cubic p t) z w = 0 ∧
      x = (kappa1 p t)*z^2/(1+w) ∧ d = (kappa2 p t)*z^2/(z^2+w) := by
  have hc := (coefficients p t hp ht0 ht1 hsum)
  have hce : (Core.eps p t) ≠ 0 := ne_of_gt hc.1
  have hz2 : 0 < z^2 := sq_pos_of_pos hz
  have huP : 0 < 1+w := (mul_pos_iff_of_pos_right hx).mp (hu ▸ mul_pos hc.2.1 hz2)
  have hvP : 0 < z^2+w := (mul_pos_iff_of_pos_right ht).mp (hv ▸ mul_pos hc.2.2.1 hz2)
  have hqP : 0 < z^2-z+1+w := by
    by_cases h : z ≤ 1
    · nlinarith only [hvP, sq_nonneg (z-1), huP, h, hz]
    · have : 1 < z := lt_of_not_ge h
      nlinarith only [hvP, huP, this, sq_nonneg (z-1)]
  have hsP : 0 < z^2+1+w := by linarith only [hvP]
  have hxx : x = (kappa1 p t)*z^2/(1+w) := (eq_div_iff (ne_of_gt huP)).2 (by nlinarith only [hu])
  have htt : d = (kappa2 p t)*z^2/(z^2+w) := (eq_div_iff (ne_of_gt hvP)).2 (by nlinarith only [hv])
  have hu' : (1+w)*x*(Core.eps p t) = (1-(B p t))*z^2 := by
    rw [hu]; dsimp [kappa1]; field_simp
  have hv' : (z^2+w)*d*(Core.eps p t) = (1-(A p t))*z^2 := by
    rw [hv]; dsimp [kappa2]; field_simp
  have hq' : (z^2-z+1+w)*y*(Core.eps p t) = Real.sqrt ((A p t)*(B p t))*z^2 := by
    rw [hq]; field_simp
  have hsq := Real.sq_sqrt hc.2.2.2.1
  have hpoly : ((w*(z^2-z+1+w)^2*(Core.eps p t)-(A p t)*(B p t)*z^2*(z-1)^2)*(z^2+1+w))*z^2 = 0 := by
    linear_combination
      -hd*(1+w)*(z^2+w)*(z^2-z+1+w)^2*(Core.eps p t) +
      hu'*((z^2+w)*d*(Core.eps p t))*(z^2-z+1+w)^2 +
      hv'*((1-(B p t))*z^2)*(z^2-z+1+w)^2 -
      hq'*((z^2-z+1+w)*y*(Core.eps p t)+Real.sqrt ((A p t)*(B p t))*z^2)*(1+w)*(z^2+w) -
      hsq*z^4*(1+w)*(z^2+w) +
      hc.2.2.2.2*z^4*(z^2-z+1+w)^2
  have hpoly' : w*(z^2-z+1+w)^2*(Core.eps p t)-(A p t)*(B p t)*z^2*(z-1)^2 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right (ne_of_gt hz2))).resolve_right (ne_of_gt hsP)
  have heq : (cubic p t) z w = 0 := by
    dsimp [cubic, C, beta]
    apply (mul_right_cancel₀ hce)
    convert hpoly' using 1 <;> field_simp
    ring
  have hnonneg : 0 ≤ w := by
    have hb : 0 ≤ (beta p t) := div_nonneg hc.2.2.2.1 hc.1.le
    have hr : 0 ≤ (beta p t)*z^2*(z-1)^2 := mul_nonneg (mul_nonneg hb hz2.le) (sq_nonneg _)
    have hqq : 0 < (z^2-z+1+w)^2 := sq_pos_of_pos hqP
    have hmul : 0 ≤ w*(z^2-z+1+w)^2 := by
      dsimp [cubic, C] at heq
      linarith only [heq, hr]
    exact nonneg_of_mul_nonneg_left hmul hqq
  exact ⟨hnonneg, heq, hxx, htt⟩

lemma cp_entries (α : Fin 2 → ℝ) (hα : ∀ i, 0 < α i) :
    let X := Core.G (Core.K0 p t) α
    let σ := (1-(A p t))*X 0 0 + (1-(B p t))*X 1 1-2*Real.sqrt ((A p t)*(B p t))*X 0 1
    (X 0 0*X 1 1-(X 0 1)^2)*(Core.eps p t) = α 0*α 1 ∧
      (σ-α 0)*X 0 0 = (kappa1 p t)*α 0*α 1 ∧
      (σ-α 1)*X 1 1 = (kappa2 p t)*α 0*α 1 ∧
      (σ-Real.sqrt (α 0)*Real.sqrt (α 1))*X 0 1 =
        Real.sqrt ((A p t)*(B p t))/(Core.eps p t)*α 0*α 1 := by
  dsimp only
  let X := Core.G (Core.K0 p t) α
  obtain ⟨hX, hEq⟩ := core_spec p t ht0 ht1 hsum α hα
  have hsym : X 1 0 = X 0 1 := by simpa using hX.isHermitian.apply 0 1
  change X * Core.K0 p t * X = Core.E α * X * Core.E α at hEq
  have hdet := congrArg Matrix.det hEq
  have hsq := Real.sq_sqrt (coefficients p t hp ht0 ht1 hsum).2.2.2.1
  have hdK : Matrix.det (Core.K0 p t) = (Core.eps p t) := by
    rw [Matrix.det_fin_two]
    rw [kernel_entries p t hp ht0 ht1]
    simp only [ Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hid := (coefficients p t hp ht0 ht1 hsum).2.2.2.2
    nlinarith only [hsq, hid]
  have hdE : (Matrix.det (Core.E α))^2 = α 0*α 1 := by
    simp only [Core.E, Matrix.det_diagonal, Fin.prod_univ_two, mul_pow,
      Real.sq_sqrt (hα 0).le, Real.sq_sqrt (hα 1).le]
  have hd : (X 0 0*X 1 1-(X 0 1)^2)*(Core.eps p t) = α 0*α 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hdK] at hdet
    have hdpos : 0 < X.det := hX.det_pos
    have hh : X.det*(Core.eps p t) = α 0*α 1 := by
      have : X.det*(X.det*(Core.eps p t)-α 0*α 1) = 0 := by
        linear_combination hdet + X.det*hdE
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (ne_of_gt hdpos))
    simpa only [Matrix.det_fin_two, hsym, pow_two] using hh
  have he0 := congrFun (congrFun hEq 0) 0
  have he1 := congrFun (congrFun hEq 1) 1
  have he01 := congrFun (congrFun hEq 0) 1
  change _ = _ at he0 he1 he01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, kernel_entries p t hp ht0 ht1, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Core.E, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    zero_mul, mul_zero, zero_add, add_zero] at he0 he1 he01
  change (X 0 0*(1-(A p t))+X 0 1*(-Real.sqrt ((A p t)*(B p t))))*X 0 0+
    (X 0 0*(-Real.sqrt ((A p t)*(B p t)))+X 0 1*(1-(B p t)))*X 1 0 =
      Real.sqrt (α 0)*X 0 0*Real.sqrt (α 0) at he0
  change (X 1 0*(1-(A p t))+X 1 1*(-Real.sqrt ((A p t)*(B p t))))*X 0 1+
    (X 1 0*(-Real.sqrt ((A p t)*(B p t)))+X 1 1*(1-(B p t)))*X 1 1 =
      Real.sqrt (α 1)*X 1 1*Real.sqrt (α 1) at he1
  change (X 0 0*(1-(A p t))+X 0 1*(-Real.sqrt ((A p t)*(B p t))))*X 0 1+
    (X 0 0*(-Real.sqrt ((A p t)*(B p t)))+X 0 1*(1-(B p t)))*X 1 1 =
      Real.sqrt (α 0)*X 0 1*Real.sqrt (α 1) at he01
  rw [hsym] at he0 he1
  have hce : (Core.eps p t) ≠ 0 := ne_of_gt (coefficients p t hp ht0 ht1 hsum).1
  have hs0 := Real.sq_sqrt (hα 0).le
  have hs1 := Real.sq_sqrt (hα 1).le
  refine ⟨hd, ?_, ?_, ?_⟩
  · change (_-α 0)*X 0 0 = _
    dsimp [kappa1]
    apply (mul_right_cancel₀ (ne_of_gt (coefficients p t hp ht0 ht1 hsum).1))
    field_simp [hce]
    linear_combination (Core.eps p t)*he0 + (1-(B p t))*hd + (Core.eps p t)*X 0 0*hs0
  · change (_-α 1)*X 1 1 = _
    dsimp [kappa2]
    apply (mul_right_cancel₀ (ne_of_gt (coefficients p t hp ht0 ht1 hsum).1))
    field_simp [hce]
    linear_combination (Core.eps p t)*he1 + (1-(A p t))*hd + (Core.eps p t)*X 1 1*hs1
  · change (_-Real.sqrt (α 0)*Real.sqrt (α 1))*X 0 1 = _
    apply (mul_right_cancel₀ (ne_of_gt (coefficients p t hp ht0 ht1 hsum).1))
    field_simp [hce]
    linear_combination (Core.eps p t)*he01 + Real.sqrt ((A p t)*(B p t))*hd

lemma core_parameter (α : Fin 2 → ℝ) (hα : ∀ i, 0 < α i) :
    let z := Real.sqrt (α 0) / Real.sqrt (α 1)
    ∃ w : ℝ, 0 ≤ w ∧ (cubic p t) z w = 0 ∧
      Core.G (Core.K0 p t) α 0 0 = α 1*(kappa1 p t)*z^2/(1+w) ∧
      Core.G (Core.K0 p t) α 1 1 = α 1*(kappa2 p t)*z^2/(z^2+w) := by
  dsimp only
  set z := Real.sqrt (α 0) / Real.sqrt (α 1) with hzdef
  have hs : α 1 ≠ 0 := ne_of_gt (hα 1)
  have hsqrt : Real.sqrt (α 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hα 1))
  have hz : 0 < z := div_pos (Real.sqrt_pos.2 (hα 0)) (Real.sqrt_pos.2 (hα 1))
  have hr : α 0 = α 1*z^2 := by
    rw [hzdef, div_pow, Real.sq_sqrt (hα 0).le, Real.sq_sqrt (hα 1).le]
    field_simp
  have hsr : Real.sqrt (α 0)*Real.sqrt (α 1) = α 1*z := by
    rw [hzdef]
    apply (mul_right_cancel₀ hsqrt)
    field_simp
    rw [Real.sq_sqrt (hα 1).le]
  let X := Core.G (Core.K0 p t) α
  let σ := (1-(A p t))*X 0 0+(1-(B p t))*X 1 1-2*Real.sqrt ((A p t)*(B p t))*X 0 1
  let w := σ / α 1 - z^2 - 1
  let x := X 0 0 / α 1
  let y := X 0 1 / α 1
  let d := X 1 1 / α 1
  obtain ⟨hd, h0, h1, h01⟩ := cp_entries p t hp ht0 ht1 hsum α hα
  change (X 0 0*X 1 1-(X 0 1)^2)*(Core.eps p t) = α 0*α 1 at hd
  change (σ-α 0)*X 0 0 = (kappa1 p t)*α 0*α 1 at h0
  change (σ-α 1)*X 1 1 = (kappa2 p t)*α 0*α 1 at h1
  change (σ-Real.sqrt (α 0)*Real.sqrt (α 1))*X 0 1 =
    Real.sqrt ((A p t)*(B p t))/(Core.eps p t)*α 0*α 1 at h01
  rw [hsr] at h01
  rw [hr] at hd h0 h1 h01
  have hX := (core_spec p t ht0 ht1 hsum α hα).1
  have hx : 0 < x := div_pos (hX.diag_pos (i := 0)) (hα 1)
  have ht : 0 < d := div_pos (hX.diag_pos (i := 1)) (hα 1)
  have hd' : (x*d-y^2)*(Core.eps p t) = z^2 := by
    dsimp [x,y,d]
    field_simp [hs]
    linear_combination hd
  have hu : (1+w)*x = (kappa1 p t)*z^2 := by
    dsimp [w,x]
    field_simp [hs]
    linear_combination h0
  have hv : (z^2+w)*d = (kappa2 p t)*z^2 := by
    dsimp [w,d]
    field_simp [hs]
    linear_combination h1
  have hq : (z^2-z+1+w)*y = Real.sqrt ((A p t)*(B p t))/(Core.eps p t)*z^2 := by
    dsimp [w,y]
    field_simp [hs]
    linear_combination h01
  obtain ⟨hw, hc, hxx, htt⟩ := cp_scalar p t hp ht0 ht1 hsum z w x y d hz hx ht hd' hu hv hq
  refine ⟨w, hw, hc, ?_, ?_⟩
  · change X 0 0 = _
    change X 0 0 / α 1 = _ at hxx
    have := (div_eq_iff hs).mp hxx
    calc
      X 0 0 = ((kappa1 p t)*z^2/(1+w))*α 1 := this
      _ = _ := by ring
  · change X 1 1 = _
    change X 1 1 / α 1 = _ at htt
    have := (div_eq_iff hs).mp htt
    calc
      X 1 1 = ((kappa2 p t)*z^2/(z^2+w))*α 1 := this
      _ = _ := by ring

end Parameters

lemma cubic_unique (p : ℕ) (t : Fin 2 → ℝ) {z u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpu : cubic p t z u = 0) (hpv : cubic p t z v = 0) : u = v := by
  have hc : 0 < C z := by dsimp [C]; nlinarith [sq_nonneg (z-1/2)]
  have hi : ∀ a b : ℝ, 0 ≤ a → a < b →
      a * (C z + a)^2 < b * (C z + b)^2 := by
    intro a b ha hab
    have hca : 0 < C z + a := by linarith
    gcongr
  unfold cubic at hpu hpv
  rcases lt_trichotomy u v with huv | huv | huv
  · have := hi u v hu huv
    linarith
  · exact huv
  · have := hi v u hv huv
    linarith

lemma ratio_square {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i) :
    α 1 * (Real.sqrt (α 0) / Real.sqrt (α 1))^2 = α 0 := by
  rw [div_pow, Real.sq_sqrt (hα 0).le, Real.sq_sqrt (hα 1).le]
  field_simp [(hα 1).ne']

section Normalization
variable (p : ℕ) (t : Fin 2 → ℝ) (hp : 0 < p)
    (ht0 : 0 < t 0) (ht1 : 0 < t 1) (hsum : t 0 + t 1 < (p : ℝ))
    (n : Fin 2 → ℝ) (r : Fin 2 → ℕ) (hn0 : 0 < n 0) (hr : ∀ i, 1 ≤ r i)
include hp ht0 ht1 hsum hr

lemma scale_den_pos {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w) :
    0 < rho r 0 * z^2 + g1 p t z w := by
  have hk := (coefficients p t hp ht0 ht1 hsum).2.1
  have hg : 0 < g1 p t z w := by unfold g1; positivity
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (rho_nonneg r 0 (hr 0)) (sq_nonneg z)) hg

include hn0

lemma scale_pos {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w) :
    0 < s p t n r z w := by
  exact div_pos hn0 (scale_den_pos p t hp ht0 ht1 hsum r hr hz hw)

lemma alpha_pos {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w) :
    ∀ i, 0 < alpha p t n r z w i := by
  have hscale := scale_pos p t hp ht0 ht1 hsum n r hn0 hr hz hw
  intro i
  fin_cases i <;> dsimp [alpha] <;> positivity

lemma alpha_ratio {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w) :
    Real.sqrt (alpha p t n r z w 0) / Real.sqrt (alpha p t n r z w 1) = z := by
  have hscale := scale_pos p t hp ht0 ht1 hsum n r hn0 hr hz hw
  rw [← Real.sqrt_div (alpha_pos p t hp ht0 ht1 hsum n r hn0 hr hz hw 0).le]
  have he : alpha p t n r z w 0 / alpha p t n r z w 1 = z^2 := by
    dsimp [alpha]
    field_simp [hscale.ne']
  rw [he, Real.sqrt_sq hz.le]

lemma alpha_core_diag {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w)
    (hc : cubic p t z w = 0) :
    Core.G (Core.K0 p t) (alpha p t n r z w) 0 0 = s p t n r z w * g1 p t z w ∧
    Core.G (Core.K0 p t) (alpha p t n r z w) 1 1 = s p t n r z w * g2 p t z w := by
  obtain ⟨v, hv, hcv, hg0, hg1⟩ := core_parameter p t hp ht0 ht1 hsum
    (alpha p t n r z w) (alpha_pos p t hp ht0 ht1 hsum n r hn0 hr hz hw)
  rw [alpha_ratio p t hp ht0 ht1 hsum n r hn0 hr hz hw] at hcv hg0 hg1
  have he := cubic_unique p t hv hw hcv hc
  subst v
  constructor
  · rw [hg0]
    simp only [alpha, Matrix.cons_val_one, Matrix.cons_val_fin_one, g1]
    ring
  · rw [hg1]
    simp only [alpha, Matrix.cons_val_one, Matrix.cons_val_fin_one, g2]
    ring

lemma normalized_alpha_iff {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w)
    (hc : cubic p t z w = 0) :
    Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) (alpha p t n r z w) ↔
      normResidual p t n r z w = 0 := by
  have hden := scale_den_pos p t hp ht0 ht1 hsum r hr hz hw
  have hs : s p t n r z w * (rho r 0 * z^2 + g1 p t z w) = n 0 :=
    div_mul_cancel₀ _ hden.ne'
  have hg := alpha_core_diag p t hp ht0 ht1 hsum n r hn0 hr hz hw hc
  have heq : normResidual p t n r z w = 0 ↔
      n 1 * (rho r 0 * z^2 + g1 p t z w) = n 0 * (rho r 1 + g2 p t z w) := by
    have hd1 : 1 + w ≠ 0 := by positivity
    have hd2 : z^2 + w ≠ 0 := by positivity
    unfold normResidual g1 g2
    field_simp [hd1, hd2]
    constructor <;> intro h <;> nlinarith only [h]
  constructor
  · intro hn
    apply heq.mpr
    have hn1 := hn.2 1
    change rho r 1 * s p t n r z w +
      Core.G (Core.K0 p t) (alpha p t n r z w) 1 1 = n 1 at hn1
    rw [hg.2] at hn1
    linear_combination (rho r 1 + g2 p t z w) * hs -
      (rho r 0 * z^2 + g1 p t z w) * hn1
  · intro hn
    have hn' := heq.mp hn
    refine ⟨alpha_pos p t hp ht0 ht1 hsum n r hn0 hr hz hw, ?_⟩
    intro i
    fin_cases i
    · change rho r 0 * (s p t n r z w * z^2) +
        Core.G (Core.K0 p t) (alpha p t n r z w) 0 0 = n 0
      rw [hg.1]
      nlinarith only [hs]
    · change rho r 1 * s p t n r z w +
        Core.G (Core.K0 p t) (alpha p t n r z w) 1 1 = n 1
      rw [hg.2]
      apply (mul_right_cancel₀ hden.ne')
      linear_combination (rho r 1 + g2 p t z w) * hs - hn'

lemma normalized_extract (α : Fin 2 → ℝ)
    (hn : Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) α) :
    ∃ z w : ℝ, 0 < z ∧ 0 ≤ w ∧ cubic p t z w = 0 ∧
      normResidual p t n r z w = 0 ∧ alpha p t n r z w = α := by
  let z := Real.sqrt (α 0) / Real.sqrt (α 1)
  have hz : 0 < z := div_pos (Real.sqrt_pos.mpr (hn.1 0)) (Real.sqrt_pos.mpr (hn.1 1))
  obtain ⟨w, hw, hc, hg0, hg1⟩ := core_parameter p t hp ht0 ht1 hsum α hn.1
  change cubic p t z w = 0 at hc
  change Core.G (Core.K0 p t) α 0 0 = α 1 * kappa1 p t * z^2 / (1+w) at hg0
  have hratio : α 1 * z^2 = α 0 := ratio_square hn.1
  have hnorm : α 1 * (rho r 0 * z^2 + g1 p t z w) = n 0 := by
    have hn0' := hn.2 0
    rw [hg0, ← hratio] at hn0'
    change rho r 0 * (α 1 * z^2) + α 1 * kappa1 p t * z^2 / (1+w) = n 0 at hn0'
    dsimp [g1]
    linear_combination hn0'
  have hscale : s p t n r z w = α 1 := by
    unfold s
    exact (div_eq_iff (scale_den_pos p t hp ht0 ht1 hsum r hr hz hw).ne').mpr hnorm.symm
  have ha : alpha p t n r z w = α := by
    ext i
    fin_cases i
    · simp [alpha, hscale, hratio]
    · simp [alpha, hscale]
  refine ⟨z, w, hz, hw, hc, ?_, ha⟩
  apply (normalized_alpha_iff p t hp ht0 ht1 hsum n r hn0 hr hz hw hc).mp
  rw [ha]
  exact hn

lemma alpha_injective : Set.InjOn
    (fun zw : ℝ × ℝ => alpha p t n r zw.1 zw.2)
    {zw : ℝ × ℝ | 0 < zw.1 ∧ 0 ≤ zw.2 ∧ cubic p t zw.1 zw.2 = 0 ∧
      normResidual p t n r zw.1 zw.2 = 0} := by
  rintro ⟨z, w⟩ ⟨hz, hw, hc, _⟩ ⟨z', w'⟩ ⟨hz', hw', hc', _⟩ he
  have hzEq := congrArg (fun a : Fin 2 → ℝ => Real.sqrt (a 0) / Real.sqrt (a 1)) he
  dsimp only at hzEq
  rw [alpha_ratio p t hp ht0 ht1 hsum n r hn0 hr hz hw,
    alpha_ratio p t hp ht0 ht1 hsum n r hn0 hr hz' hw'] at hzEq
  change z = z' at hzEq
  subst z'
  have hwEq := cubic_unique p t hw hw' hc hc'
  change w = w' at hwEq
  subst w'
  rfl

end Normalization

theorem solution :
    ∀ (p : ℕ) (t n : Fin 2 → ℝ) (r : Fin 2 → ℕ),
  0 < p →
  0 < t 0 →
  0 < t 1 →
  t 0 + t 1 < (p : ℝ) →
  0 < n 0 →
  0 < n 1 →
  (∀ i, 1 ≤ r i) →
  Set.Finite {zw : ℝ × ℝ |
    0 < zw.1 ∧ 0 ≤ zw.2 ∧
    TwoCore.cubic p t zw.1 zw.2 = 0 ∧
    TwoCore.normResidual p t n r zw.1 zw.2 = 0} ∧
  Set.BijOn
    (fun zw : ℝ × ℝ => TwoCore.alpha p t n r zw.1 zw.2)
    {zw : ℝ × ℝ |
      0 < zw.1 ∧ 0 ≤ zw.2 ∧
      TwoCore.cubic p t zw.1 zw.2 = 0 ∧
      TwoCore.normResidual p t n r zw.1 zw.2 = 0}
    {α : Fin 2 → ℝ |
      Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) α} := by
  intro p t n r hp ht0 ht1 hsum hn0 hn1 hr
  have hmaps : Set.MapsTo (fun zw : ℝ × ℝ => alpha p t n r zw.1 zw.2)
      {zw | 0 < zw.1 ∧ 0 ≤ zw.2 ∧ cubic p t zw.1 zw.2 = 0 ∧
        normResidual p t n r zw.1 zw.2 = 0}
      {α | Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) α} := by
    rintro ⟨z, w⟩ ⟨hz, hw, hc, hn⟩
    exact (normalized_alpha_iff p t hp ht0 ht1 hsum n r hn0 hr hz hw hc).mpr hn
  have hinj := alpha_injective p t hp ht0 ht1 hsum n r hn0 hr
  have hfinite :=
    FixedPoints.Proofs.EqualWeightMerging.finiteness_of_repeated_weight_order_three.finite_two
      p n (fun i => (r i : ℝ)) t
      (by simpa only [Fin.forall_fin_two] using And.intro hn0 hn1)
      (fun i => by change (1 : ℝ) ≤ (r i : ℝ); exact_mod_cast hr i)
      (by simpa only [Fin.forall_fin_two] using And.intro ht0 ht1)
      (by simpa only [Fin.sum_univ_two] using hsum)
  refine ⟨Set.Finite.of_injOn hmaps hinj hfinite, hmaps, hinj, ?_⟩
  intro α hα
  obtain ⟨z, w, hz, hw, hc, hn, ha⟩ :=
    normalized_extract p t hp ht0 ht1 hsum n r hn0 hr α hα
  exact ⟨(z, w), ⟨hz, hw, hc, hn⟩, ha⟩

end FixedPoints.Proofs.TwoCoreAlgebraic.finite_algebraic_classification_of_all_normalized
