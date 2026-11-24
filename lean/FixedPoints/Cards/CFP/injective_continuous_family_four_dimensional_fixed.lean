-- generated from card 01a12a3b-24ad-796e-b295-ab260fc9a245
-- statement-hash: sha256v2:103bd91950e9f8194c8e6324e984ddfd7d90a6ea463da54f7909ca35645baee3
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.CFP.injective_continuous_family_four_dimensional_fixed

open Matrix
open scoped Matrix.Norms.Elementwise

namespace FixedPoints.CFP

theorem injective_continuous_family_four_dimensional_fixed :
    ∀ u : ℝ, u ∈ Set.Icc (1 / 3 : ℝ) 1 →
      CFP.R u ∈ CFP.CorrelationMatrices 4 ∧
      (CFP.R u).rank = 2 ∧
      (∀ i : Fin 4, 0 < rowLen (CFP.R u) i) ∧
      CFP.C (CFP.R u) = CFP.R u ∧
      ContinuousOn CFP.R (Set.Icc (1 / 3 : ℝ) 1) ∧
      Set.InjOn CFP.R (Set.Icc (1 / 3 : ℝ) 1) ∧
      (∀ t ∈ Set.Ioo (1 / 3 : ℝ) 1,
        AnalyticAt ℝ CFP.R t ∧ Function.Injective (fderiv ℝ CFP.R t)) ∧
      Topology.IsEmbedding (fun t : Set.Ioo (1 / 3 : ℝ) 1 => CFP.R t) ∧
      ¬ (FixedPointSet 4).Countable := by exact_reverting @Proofs.CFP.injective_continuous_family_four_dimensional_fixed.solution

end FixedPoints.CFP
