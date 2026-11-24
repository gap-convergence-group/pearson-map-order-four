-- generated from card 01a2067e-72d8-7616-af08-122d9d677839
-- statement-hash: sha256v2:9d8d6dd0dff949e9c0115e9419d705c476900df3e653779eb88a13d44df1c4ef
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards
import FixedPoints.Proofs.GC4.cutoff_nonlinear_terms

open scoped NNReal

namespace FixedPoints.GC4

theorem cutoff_nonlinear_terms :
    ∀ {V Y Z : Type _}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      (h : V × Y → Z),
      ContDiffAt ℝ 1 h 0 → h 0 = 0 → fderiv ℝ h 0 = 0 →
        ∀ δ : ℝ≥0, 0 < δ →
          ∃ r : ℝ, 0 < r ∧ ∃ h' : V × Y → Z,
            LipschitzWith δ h' ∧ Set.EqOn h' h (Metric.ball 0 r) := by exact_reverting @Proofs.GC4.cutoff_nonlinear_terms.solution

end FixedPoints.GC4
