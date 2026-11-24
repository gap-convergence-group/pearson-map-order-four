-- generated from card 01a0e698-bf40-7587-b867-e331ce4f1f4b
-- statement-hash: sha256v2:69dfe64b0b6ba0751b44c99d67cbe12a3c3c34e53631ee5f5ef60152f965f4aa
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.Core.weight_correction

open Matrix

namespace FixedPoints.Core

theorem weight_correction :
    ∀ {m : ℕ} (p : ℕ) (t n r α : Fin m → ℝ),
      (∀ a, 0 < t a) →
      (∑ a, t a) < (p : ℝ) →
      (∀ a, 0 < n a) →
      (∀ a, 1 ≤ r a) →
      Core.Normalized (Core.K0 p t) n r α →
      ∀ i : Fin m,
        α i = n i / (r i - 1 + (Core.K0 p t)⁻¹ i i) +
          dotProduct (Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i)
            ((Core.G (Core.K0 p t) α)⁻¹ *ᵥ
              Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i) /
            (r i - 1 + (Core.K0 p t)⁻¹ i i) ∧
        n i / (r i - 1 + (Core.K0 p t)⁻¹ i i) ≤ α i ∧
        α i < n i / r i := by exact_reverting @Proofs.Core.weight_correction.solution

end FixedPoints.Core
