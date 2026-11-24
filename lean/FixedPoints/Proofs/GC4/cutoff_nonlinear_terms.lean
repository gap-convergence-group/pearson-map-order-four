import FixedPoints.Base

/-! Proof of card `cutoff_nonlinear_terms` (01a2067e-72d8). -/

open scoped NNReal

namespace FixedPoints.Proofs.GC4.cutoff_nonlinear_terms

/-- A `C¹` map with vanishing derivative at `0` is `δ / C`-Lipschitz on a small ball, and the
finite-dimensional Lipschitz extension theorem (constant `C = lipschitzExtensionConstant Z`)
extends it to a globally `δ`-Lipschitz map agreeing with it on that ball. -/
theorem solution :
    ∀ {V Y Z : Type _}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      (h : V × Y → Z),
      ContDiffAt ℝ 1 h 0 → h 0 = 0 → fderiv ℝ h 0 = 0 →
        ∀ δ : ℝ≥0, 0 < δ →
          ∃ r : ℝ, 0 < r ∧ ∃ h' : V × Y → Z,
            LipschitzWith δ h' ∧ Set.EqOn h' h (Metric.ball 0 r) := by
  intro V Y Z _ _ _ _ _ _ _ _ _ h hC _ hD δ hδ
  set C : ℝ≥0 := lipschitzExtensionConstant Z with hCdef
  have hCpos : 0 < C := lipschitzExtensionConstant_pos Z
  have hK : ‖fderiv ℝ h 0‖₊ < δ / C := by
    rw [hD, nnnorm_zero]
    exact div_pos hδ hCpos
  obtain ⟨t, ht, hLip⟩ := hC.exists_lipschitzOnWith_of_nnnorm_lt (δ / C) hK
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨g, hg, hEq⟩ := (hLip.mono hball).extend_finite_dimension
  refine ⟨r, hr, g, ?_, hEq.symm⟩
  have : C * (δ / C) = δ := mul_div_cancel₀ δ hCpos.ne'
  rw [← hCdef, this] at hg
  exact hg

end FixedPoints.Proofs.GC4.cutoff_nonlinear_terms
