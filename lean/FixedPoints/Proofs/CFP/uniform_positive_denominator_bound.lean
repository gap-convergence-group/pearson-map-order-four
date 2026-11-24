import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.CFP.uniform_centered_row_length_bounds
import FixedPoints.Cards.CFP.unbalanced_four_dimensional_continuum_fixed_points
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.uniform_positive_denominator_bound

theorem solution :
    ∀ (u : ℝ), u ∈ Set.Icc (1 / 3 : ℝ) 1 →
  ∀ i : Fin 4, (16 / 9 : ℝ) ≤ rowLenSq (CFP.R u) i := by
  intro u hu i
  let v : ℝ → ℝ := fun t => (-t + Real.sqrt (12 - 8 * t ^ 2)) / 3
  let X : ℝ → Matrix (Fin 4) (Fin 2) ℝ := fun t =>
    !![t, Real.sqrt (1 - t ^ 2);
       t, -Real.sqrt (1 - t ^ 2);
       -v t, Real.sqrt (1 - (v t) ^ 2);
       -v t, -Real.sqrt (1 - (v t) ^ 2)]
  have hfamily :=
    (FixedPoints.CFP.unbalanced_four_dimensional_continuum_fixed_points v X
      (by intro t ht; rfl) (by intro t ht; rfl)).2.2 u hu
  rcases hfamily with ⟨hR, _, _, _, _, _, hpos, _⟩
  have hbound :=
    ((FixedPoints.CFP.uniform_centered_row_length_bounds u (v u) (X u)
      hu rfl rfl).2 i).1
  rw [← hR] at hbound
  simpa only [rowLen, Real.sq_sqrt (hpos i).le] using hbound

end FixedPoints.Proofs.CFP.uniform_positive_denominator_bound
