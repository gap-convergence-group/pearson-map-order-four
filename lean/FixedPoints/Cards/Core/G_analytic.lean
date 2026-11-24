-- generated from card 01a0e698-bf4e-7931-a785-4c10fe57288a
-- statement-hash: sha256v2:49a0430ffeb1c3efbec191e7211c56f0973a521b4b704fc097a1b42048c53131
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.Core.G_analytic

open scoped Matrix.Norms.Elementwise

namespace FixedPoints.Core

theorem G_analytic :
    ∀ {m : ℕ} (K : selfAdjoint (Matrix (Fin m) (Fin m) ℝ))
        (α : Fin m → ℝ)
        (hK : (K : Matrix (Fin m) (Fin m) ℝ).PosDef)
        (hα : ∀ a, 0 < α a),
      AnalyticAt ℝ
        (fun x : selfAdjoint (Matrix (Fin m) (Fin m) ℝ) × (Fin m → ℝ) =>
          Core.G (x.1 : Matrix (Fin m) (Fin m) ℝ) x.2)
        (K, α) := by exact_reverting @Proofs.Core.G_analytic.solution

end FixedPoints.Core
