import FixedPoints.Defs
import FixedPoints.Cards.Core.G_loewner_bounds
open Matrix
open scoped BigOperators
open FixedPoints.Core
namespace FixedPoints.Proofs.Core.G_diag_bounds

theorem solution :
    ∀ {m p : ℕ} (t α : Fin m → ℝ)
  (ht : ∀ a, 0 < t a)
  (hsum : (∑ a, t a) < (p : ℝ))
  (hα : ∀ a, 0 < α a),
  ∀ a : Fin m,
    α a ≤ Core.G (Core.K0 p t) α a a ∧
    Core.G (Core.K0 p t) α a a ≤ α a / Core.eps p t := by
  intro m p t α ht hsum hα a
  obtain ⟨hlower, hupper⟩ := FixedPoints.Core.G_loewner_bounds p t α ht hsum hα
  constructor
  · simpa only [Matrix.sub_apply, Matrix.diagonal_apply_eq, sub_nonneg] using
      (Matrix.le_iff.mp hlower).diag_nonneg (i := a)
  · simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul, sub_nonneg, div_eq_mul_inv, mul_comm] using
      (Matrix.le_iff.mp hupper).diag_nonneg (i := a)

end FixedPoints.Proofs.Core.G_diag_bounds
