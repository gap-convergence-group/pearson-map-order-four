import FixedPoints.Defs
import FixedPoints.Cards.Core.G_analytic
import FixedPoints.Cards.Core.G_diag_bounds

/-!
# `Core.weights_exist` from Brouwer's fixed point theorem

Mathlib has no proof of Brouwer's fixed point theorem (checked 2026-10-08 against the pinned
`v4.28.0` and the upstream main branch). `BrouwerBox` states it for boxes and is taken as a
hypothesis; `weights_exist_of_brouwer` proves everything else of `thm:weights-exist`.
This is **not** the card `Core.weights_exist`, which stays `sorry` because a card statement may not
carry an extra hypothesis. Once `BrouwerBox` is proved, the card follows by one application.
-/

open Matrix

namespace FixedPoints.Helpers

/-- Brouwer's fixed point theorem for boxes in `ℝ^m`: a continuous self-map of a nonempty
closed box `[lo, hi]` has a fixed point. Mathlib has no proof of it, so it is a hypothesis here.
It is a true theorem (every box is homeomorphic to a closed ball); nothing is assumed beyond it. -/
def BrouwerBox : Prop :=
  ∀ (m : ℕ) (lo hi : Fin m → ℝ), lo ≤ hi →
    ∀ f : (Fin m → ℝ) → (Fin m → ℝ),
      ContinuousOn f (Set.Icc lo hi) → Set.MapsTo f (Set.Icc lo hi) (Set.Icc lo hi) →
        ∃ x ∈ Set.Icc lo hi, f x = x


open scoped Matrix.Norms.Elementwise

/-- `Core.weights_exist` (`thm:weights-exist`) from Brouwer's theorem on a box, following the
manuscript: the outer map `T_a(α) = n_a α_a / ((r_a - 1) α_a + G_aa(α))` sends the box
`n_a / (r_a - 1 + ε⁻¹) ≤ α_a ≤ n_a / r_a` into itself, `G` is continuous in `α` (`G_analytic`), and a
fixed point of `T` with `α_a > 0` is exactly a solution of `(r_a - 1) α_a + G_aa(α) = n_a`. -/
theorem weights_exist_of_brouwer (hB : BrouwerBox) :
    ∀ (m p : ℕ) (t n r : Fin m → ℝ),
      (∀ a, 0 < t a) →
      (∑ a, t a) < (p : ℝ) →
      (∀ a, 0 < n a) →
      (∀ a, 1 ≤ r a) →
      ∃ α : Fin m → ℝ, Core.Normalized (Core.K0 p t) n r α := by
  intro m p t n r ht hs hn hr
  obtain ⟨he, hK, _, _⟩ := Proofs.Core.G_loewner_bounds.kernel_bounds p t ht hs
  have he1 : Core.eps p t ≤ 1 := by
    have hnonneg : 0 ≤ (∑ a, t a) / (p : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun a _ => (ht a).le) (Nat.cast_nonneg p)
    dsimp [Core.eps]
    linarith
  have hinv : 1 ≤ (Core.eps p t)⁻¹ := (one_le_inv₀ he).mpr he1
  let lo : Fin m → ℝ := fun a => n a / (r a - 1 + (Core.eps p t)⁻¹)
  let hi : Fin m → ℝ := fun a => n a / r a
  have hrpos (a : Fin m) : 0 < r a := lt_of_lt_of_le zero_lt_one (hr a)
  have hDpos (a : Fin m) : 0 < r a - 1 + (Core.eps p t)⁻¹ := by
    linarith [hr a]
  have hlopos (a : Fin m) : 0 < lo a := div_pos (hn a) (hDpos a)
  have hlohi : lo ≤ hi := by
    intro a
    exact div_le_div_of_nonneg_left (hn a).le (hrpos a) (by linarith)
  have hpos (α : Fin m → ℝ) (hα : α ∈ Set.Icc lo hi) : ∀ a, 0 < α a :=
    fun a => lt_of_lt_of_le (hlopos a) (hα.1 a)
  have hden (α : Fin m → ℝ) (hα : α ∈ Set.Icc lo hi) (a : Fin m) :
      0 < (r a - 1) * α a + Core.G (Core.K0 p t) α a a := by
    have hg := (Core.G_diag_bounds t α ht hs (hpos α hα) a).1
    have hmul := mul_nonneg (sub_nonneg.mpr (hr a)) (hpos α hα a).le
    linarith [hpos α hα a]
  have hmaps : Set.MapsTo (Core.T (Core.K0 p t) n r) (Set.Icc lo hi)
      (Set.Icc lo hi) := by
    intro α hα
    have hbounds := Core.G_diag_bounds t α ht hs (hpos α hα)
    constructor
    · intro a
      change n a / (r a - 1 + (Core.eps p t)⁻¹) ≤
        n a * α a / ((r a - 1) * α a + Core.G (Core.K0 p t) α a a)
      apply (div_le_div_iff₀ (hDpos a) (hden α hα a)).mpr
      have hu : (r a - 1) * α a + Core.G (Core.K0 p t) α a a ≤
          (r a - 1 + (Core.eps p t)⁻¹) * α a := by
        have hg := (hbounds a).2
        rw [div_eq_mul_inv] at hg
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hu (hn a).le]
    · intro a
      change n a * α a / ((r a - 1) * α a + Core.G (Core.K0 p t) α a a) ≤
        n a / r a
      apply (div_le_div_iff₀ (hden α hα a) (hrpos a)).mpr
      have hl : r a * α a ≤ (r a - 1) * α a + Core.G (Core.K0 p t) α a a := by
        nlinarith [(hbounds a).1]
      nlinarith [mul_le_mul_of_nonneg_left hl (hn a).le]
  have hGcont (α : Fin m → ℝ) (hα : α ∈ Set.Icc lo hi) :
      ContinuousAt (fun β => Core.G (Core.K0 p t) β) α := by
    let K : selfAdjoint (Matrix (Fin m) (Fin m) ℝ) :=
      ⟨Core.K0 p t, hK.isHermitian⟩
    exact (Core.G_analytic K α hK (hpos α hα)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hcont : ContinuousOn (Core.T (Core.K0 p t) n r) (Set.Icc lo hi) := by
    apply continuousOn_pi.mpr
    intro a α hα
    have hg : ContinuousAt (fun β => Core.G (Core.K0 p t) β a a) α :=
      (continuous_apply a).continuousAt.comp
        ((continuous_apply a).continuousAt.comp (hGcont α hα))
    have hc : ContinuousAt (fun β : Fin m → ℝ =>
        n a * β a / ((r a - 1) * β a + Core.G (Core.K0 p t) β a a)) α :=
      (continuousAt_const.mul (continuous_apply a).continuousAt).div
        ((continuousAt_const.mul (continuous_apply a).continuousAt).add hg)
        (ne_of_gt (hden α hα a))
    exact hc.continuousWithinAt
  obtain ⟨α, hα, hfix⟩ := hB m lo hi hlohi (Core.T (Core.K0 p t) n r) hcont hmaps
  refine ⟨α, hpos α hα, ?_⟩
  intro a
  have hfa := congrFun hfix a
  change n a * α a / ((r a - 1) * α a + Core.G (Core.K0 p t) α a a) = α a at hfa
  have heq := (div_eq_iff (ne_of_gt (hden α hα a))).mp hfa
  exact (mul_left_cancel₀ (ne_of_gt (hpos α hα a))
    (by simpa only [mul_comm] using heq)).symm


end FixedPoints.Helpers
