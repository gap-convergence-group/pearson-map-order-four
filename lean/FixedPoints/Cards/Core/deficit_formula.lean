-- generated from card 01a0e698-bf3d-7fe0-94b7-fe008e175bd0
-- statement-hash: sha256v2:66abbe1c71e9bb4820770e9bf2640f0c66942574d0df6526c7db6e1aae024c0d
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.Core.deficit_formula

open Matrix

namespace FixedPoints.Core

theorem deficit_formula :
    ∀ {m p : ℕ} (t α : Fin m → ℝ)
      (ht : ∀ a, 0 < t a)
      (htsum : (∑ a, t a) < (p : ℝ))
      (hα : ∀ a, 0 < α a),
      ∀ i : Fin m,
        α i * ((Core.K0 p t)⁻¹) i i - Core.G (Core.K0 p t) α i i =
          dotProduct (Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i)
            ((Core.G (Core.K0 p t) α)⁻¹ *ᵥ
              Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i) ∧
        0 ≤ dotProduct (Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i)
          ((Core.G (Core.K0 p t) α)⁻¹ *ᵥ
            Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i) := by exact_reverting @Proofs.Core.deficit_formula.solution

end FixedPoints.Core
