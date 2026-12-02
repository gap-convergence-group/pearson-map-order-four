import Mathlib
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
import FixedPoints.Cards.FPC.selection_coupled_fixed_point_root

/-!
# The parameter of type B as the draft defines it

The draft defines `ρ` as the unique solution in `(3/25, 1/8)` of
`14 ρ - 1 - ρ² = 4 √2 ρ √(1 - ρ²)`. Lean defines `FPC.cStar` as the root of the quartic
`33 c⁴ - 28 c³ + 166 c² - 28 c + 1` in `(121/1000, 122/1000)`. This file proves that the two are the
same number: `FPC.cStar` solves the draft's equation, and any solution of it in `(3/25, 1/8)` is
`FPC.cStar`. Squaring the draft's equation gives the quartic, and the quartic is strictly increasing
on `(3/25, 1/8)`.
-/

namespace FixedPoints.Helpers.N4RhoEquation

open FixedPoints

lemma root_unique : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using
    (FixedPoints.FPC.isolating_intervals_coupled_quartic
      (Polynomial.C 33 * Polynomial.X ^ 4 - Polynomial.C 28 * Polynomial.X ^ 3 +
        Polynomial.C 166 * Polynomial.X ^ 2 - Polynomial.C 28 * Polynomial.X +
        Polynomial.C 1) rfl).2

lemma cStar_spec : (121 / 1000 < FPC.cStar ∧ FPC.cStar < 122 / 1000) ∧
    33 * FPC.cStar ^ 4 - 28 * FPC.cStar ^ 3 + 166 * FPC.cStar ^ 2 - 28 * FPC.cStar + 1 = 0 := by
  have h := root_unique
  have hc : FPC.cStar = Classical.choose h.exists := by
    unfold FPC.cStar
    simp only [h, ↓reduceDIte]
  rw [hc]
  exact Classical.choose_spec h.exists

/-- Squaring the draft's equation gives the quartic. -/
lemma quartic_of_radical (r : ℝ) (h1 : 3 / 25 < r) (h2 : r < 1 / 8)
    (h : 14 * r - 1 - r ^ 2 = 4 * Real.sqrt 2 * r * Real.sqrt (1 - r ^ 2)) :
    33 * r ^ 4 - 28 * r ^ 3 + 166 * r ^ 2 - 28 * r + 1 = 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsq : (14 * r - 1 - r ^ 2) ^ 2 = 32 * r ^ 2 * (1 - r ^ 2) := by
    rw [h, mul_pow, mul_pow, mul_pow, hs2, hs]
    ring
  linear_combination hsq

/-- The quartic takes each value at most once on `(3/25, 1/8)`. -/
lemma quartic_injective (a b : ℝ) (ha1 : 3 / 25 < a) (ha2 : a < 1 / 8) (hb1 : 3 / 25 < b)
    (hb2 : b < 1 / 8) (ha : 33 * a ^ 4 - 28 * a ^ 3 + 166 * a ^ 2 - 28 * a + 1 = 0)
    (hb : 33 * b ^ 4 - 28 * b ^ 3 + 166 * b ^ 2 - 28 * b + 1 = 0) : a = b := by
  have key : (a - b) * (33 * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) -
      28 * (a ^ 2 + a * b + b ^ 2) + 166 * (a + b) - 28) = 0 := by
    linear_combination ha - hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : a ^ 2 < 1 / 64 := by nlinarith
  have h2 : b ^ 2 < 1 / 64 := by nlinarith
  have h3 : a * b < 1 / 64 := by nlinarith
  have h4 : 0 < a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by positivity
  have hpos : 0 < 33 * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) -
      28 * (a ^ 2 + a * b + b ^ 2) + 166 * (a + b) - 28 := by linarith
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

/-- `FPC.cStar` is the unique solution in `(3/25, 1/8)` of the draft's equation. -/
theorem cStar_unique_solution :
    (3 / 25 < FPC.cStar ∧ FPC.cStar < 1 / 8) ∧
    14 * FPC.cStar - 1 - FPC.cStar ^ 2 =
      4 * Real.sqrt 2 * FPC.cStar * Real.sqrt (1 - FPC.cStar ^ 2) ∧
    ∀ r : ℝ, 3 / 25 < r → r < 1 / 8 →
      14 * r - 1 - r ^ 2 = 4 * Real.sqrt 2 * r * Real.sqrt (1 - r ^ 2) → r = FPC.cStar := by
  obtain ⟨⟨h1, h2⟩, hq⟩ := cStar_spec
  have hsel := ((FPC.selection_coupled_fixed_point_root root_unique).2 FPC.cStar h1 h2 hq).2.1
  refine ⟨⟨by linarith, by linarith⟩, by linear_combination 4 * hsel, ?_⟩
  intro r hr1 hr2 hr
  exact quartic_injective r FPC.cStar hr1 hr2 (by linarith) (by linarith)
    (quartic_of_radical r hr1 hr2 hr) hq

end FixedPoints.Helpers.N4RhoEquation
