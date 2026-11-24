import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.FPC.squared_cross_entry_certificate_coupled_representative
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.selection_coupled_fixed_point_root

theorem solution :
    ∀ (h_isolation : ∃! r : ℝ,
    (121 / 1000 < r ∧ r < 122 / 1000) ∧
      33 * r ^ 4 - 28 * r ^ 3 + 166 * r ^ 2 - 28 * r + 1 = 0),
  (∀ c : ℝ, 121 / 1000 < c → c < 122 / 1000 →
    0 < 7 * c / 2 - (1 + c ^ 2) / 4) ∧
  ∀ c : ℝ, 121 / 1000 < c → c < 122 / 1000 →
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 →
    (0 < c ∧ c < 1) ∧
    7 * c / 2 - (1 + c ^ 2) / 4 =
      Real.sqrt 2 * c * Real.sqrt (1 - c ^ 2) ∧
    c = FPC.cStar := by
  intro h_isolation
  have hsign :=
    (FixedPoints.FPC.squared_cross_entry_certificate_coupled_representative
      h_isolation).2.1
  constructor
  · intro c hl hu
    exact (hsign c hl hu).2.2
  · intro c hl hu hP
    obtain ⟨hc, hrad, hN⟩ := hsign c hl hu
    refine ⟨⟨hc, by linarith⟩, ?_, ?_⟩
    · have hright : 0 ≤ Real.sqrt 2 * c * Real.sqrt (1 - c ^ 2) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hc.le)
          (Real.sqrt_nonneg (1 - c ^ 2))
      apply (sq_eq_sq₀ hN.le hright).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt hrad.le]
      nlinarith only [hP]
    · classical
      unfold FixedPoints.FPC.cStar
      rw [dif_pos h_isolation]
      exact h_isolation.unique ⟨⟨hl, hu⟩, hP⟩
        (Classical.choose_spec h_isolation.exists)

end FixedPoints.Proofs.FPC.selection_coupled_fixed_point_root
