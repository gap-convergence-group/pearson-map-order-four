import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Helpers.SameRange.Numerics
open Polynomial
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.isolating_intervals_coupled_quartic

noncomputable def quarticValue (x : ℝ) : ℝ :=
  33 * x ^ 4 - 28 * x ^ 3 + 166 * x ^ 2 - 28 * x + 1

lemma quarticValue_continuous : Continuous quarticValue := by
  unfold quarticValue
  fun_prop

lemma quarticValue_deriv (x : ℝ) :
    HasDerivAt quarticValue (132 * x ^ 3 - 84 * x ^ 2 + 332 * x - 28) x := by
  unfold quarticValue
  convert ((((((hasDerivAt_id x).pow 4).const_mul 33).sub
    (((hasDerivAt_id x).pow 3).const_mul 28)).add
    (((hasDerivAt_id x).pow 2).const_mul 166)).sub
    ((hasDerivAt_id x).const_mul 28)).add_const 1 using 1 <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq] <;> ring

lemma quarticValue_anti :
    StrictAntiOn quarticValue (Set.Ioo (51 / 1000) (52 / 1000)) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo _ _)
    quarticValue_continuous.continuousOn
    (fun x _ => (quarticValue_deriv x).hasDerivWithinAt)
  intro x hx
  have hx' := interior_subset hx
  rcases hx' with ⟨hl, hu⟩
  have h0 : 0 ≤ x := by linarith
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : x ^ 2 ≤ x := by nlinarith [mul_nonneg h0 h1]
  have h3 : x ^ 3 ≤ x := by
    nlinarith [mul_nonneg h0 (show 0 ≤ 1 - x ^ 2 by linarith)]
  nlinarith [sq_nonneg x]

lemma quarticValue_mono :
    StrictMonoOn quarticValue (Set.Ioo (121 / 1000) (122 / 1000)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _)
    quarticValue_continuous.continuousOn
    (fun x _ => (quarticValue_deriv x).hasDerivWithinAt)
  intro x hx
  have hx' := interior_subset hx
  rcases hx' with ⟨hl, hu⟩
  have h0 : 0 ≤ x := by linarith
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : x ^ 2 ≤ x := by nlinarith [mul_nonneg h0 h1]
  nlinarith [pow_nonneg h0 3]

theorem solution :
    ∀ (P : ℝ[X]),
  P = C 33 * X ^ 4 - C 28 * X ^ 3 + C 166 * X ^ 2 - C 28 * X + C 1 →
  (∃! c : ℝ, (51 / 1000 < c ∧ c < 52 / 1000) ∧ P.eval c = 0) ∧
  (∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧ P.eval c = 0) := by
  intro P hP
  have heval (x : ℝ) : P.eval x = quarticValue x := by
    simp [hP, quarticValue]
  constructor
  · obtain ⟨c, hc, hzero⟩ :=
      FixedPoints.Helpers.SameRange.AuxNumerics.continuous_exists_zero_Ioo
        quarticValue_continuous.neg
        (show (51 / 1000 : ℝ) < 52 / 1000 by norm_num)
        (show -quarticValue (51 / 1000) < 0 by norm_num [quarticValue])
        (show 0 < -quarticValue (52 / 1000) by norm_num [quarticValue])
    have hc0 : quarticValue c = 0 := neg_eq_zero.mp hzero
    refine ⟨c, ⟨hc, (heval c).trans hc0⟩, ?_⟩
    intro y hy
    apply quarticValue_anti.injOn hy.1 hc
    rw [← heval y, hy.2, hc0]
  · obtain ⟨c, hc, hc0⟩ :=
      FixedPoints.Helpers.SameRange.AuxNumerics.continuous_exists_zero_Ioo
        quarticValue_continuous
        (show (121 / 1000 : ℝ) < 122 / 1000 by norm_num)
        (show quarticValue (121 / 1000) < 0 by norm_num [quarticValue])
        (show 0 < quarticValue (122 / 1000) by norm_num [quarticValue])
    refine ⟨c, ⟨hc, (heval c).trans hc0⟩, ?_⟩
    intro y hy
    apply quarticValue_mono.injOn hy.1 hc
    rw [← heval y, hy.2, hc0]

end FixedPoints.Proofs.FPC.isolating_intervals_coupled_quartic
