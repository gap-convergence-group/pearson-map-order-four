-- generated from card 01a2067e-72d7-7821-aeac-0090d1c46cd4
-- statement-hash: sha256v2:71d0cdc0a6798ba2b700ff50f0770bb951672ba434e46dd27153ba40aca06d73
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards
import FixedPoints.Proofs.GC4.adapted_norms

namespace FixedPoints.GC4

theorem adapted_norms :
    ∀ {V : Type _} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (C : V →ₗ[ℝ] V) (γ : ℝ),
      spectralRadius ℂ (C.baseChange ℂ) < ENNReal.ofReal γ →
        (∃ p : Seminorm ℝ V, (∀ x, p x = 0 → x = 0) ∧
            ∃ c : ℝ, c < γ ∧ ∀ x, p (C x) ≤ c * p x) ∧
        ∀ {Y : Type _} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
          (A : Y ≃ₗ[ℝ] Y),
          spectralRadius ℂ ((A.symm : Y →ₗ[ℝ] Y).baseChange ℂ) < ENNReal.ofReal γ⁻¹ →
            ∃ p : Seminorm ℝ Y, (∀ y, p y = 0 → y = 0) ∧
              ∃ c : ℝ, c < γ⁻¹ ∧ ∀ y, p (A.symm y) ≤ c * p y := by exact_reverting @Proofs.GC4.adapted_norms.solution

end FixedPoints.GC4
