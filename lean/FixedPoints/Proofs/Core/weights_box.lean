import FixedPoints.Defs
import FixedPoints.Cards.Core.G_loewner_bounds
open scoped BigOperators
open FixedPoints.Core
namespace FixedPoints.Proofs.Core.weights_box

open scoped MatrixOrder

theorem solution :
    ∀ {m : ℕ} (p : ℕ) (t n r : Fin m → ℝ),
  (∀ a, 0 < t a) →
  (∑ a, t a) < (p : ℝ) →
  (∀ a, 0 < n a) →
  (∀ a, 1 ≤ r a) →
  ∀ α : Fin m → ℝ,
    Core.Normalized (Core.K0 p t) n r α →
    ∀ a : Fin m,
      n a / (r a - 1 + (Core.eps p t)⁻¹) ≤ α a ∧
      α a ≤ n a / r a := by
  intro m p t n r ht htsum hn hr α hnorm a
  obtain ⟨hα, heq⟩ := hnorm
  obtain ⟨hlo, hhi⟩ := FixedPoints.Core.G_loewner_bounds p t α ht htsum hα
  have hlo' : 0 ≤ Core.G (Core.K0 p t) α a a - α a := by
    simpa using (Matrix.le_iff.mp hlo).diag_nonneg (i := a)
  have hhi' : 0 ≤ (Core.eps p t)⁻¹ * α a - Core.G (Core.K0 p t) α a a := by
    simpa using (Matrix.le_iff.mp hhi).diag_nonneg (i := a)
  have hrpos : 0 < r a := lt_of_lt_of_le zero_lt_one (hr a)
  have hinv : 0 < (Core.eps p t)⁻¹ := by
    nlinarith [hα a]
  have hden : 0 < r a - 1 + (Core.eps p t)⁻¹ := by
    linarith [hr a]
  constructor
  · apply (div_le_iff₀ hden).2
    nlinarith [heq a]
  · apply (le_div_iff₀ hrpos).2
    nlinarith [heq a]

end FixedPoints.Proofs.Core.weights_box
