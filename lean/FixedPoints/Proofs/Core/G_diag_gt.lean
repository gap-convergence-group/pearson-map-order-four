import FixedPoints.Defs
import FixedPoints.Cards.Core.G_loewner_bounds
import FixedPoints.Cards.Core.weight_correction
open Matrix
open scoped BigOperators
open FixedPoints.Core
namespace FixedPoints.Proofs.Core.G_diag_gt

theorem solution :
    ∀ {m p : ℕ} (t α : Fin m → ℝ)
  (ht : ∀ a, 0 < t a)
  (htsum : (∑ a, t a) < (p : ℝ))
  (hα : ∀ a, 0 < α a),
  ∀ i : Fin m, α i < Core.G (Core.K0 p t) α i i := by
  intro m p t α ht htsum hα i
  have hdiff : (Core.G (Core.K0 p t) α - diagonal α).PosSemidef :=
    (FixedPoints.Core.G_loewner_bounds p t α ht htsum hα).1
  have hn : ∀ a, 0 < Core.G (Core.K0 p t) α a a := by
    intro a
    have hdiag := hdiff.diag_nonneg (i := a)
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq] at hdiag
    exact lt_of_lt_of_le (hα a) (sub_nonneg.mp hdiag)
  have hnorm : Core.Normalized (Core.K0 p t)
      (fun a => Core.G (Core.K0 p t) α a a) (fun _ => 1) α := by
    refine ⟨hα, ?_⟩
    intro a
    simp
  have h := (FixedPoints.Core.weight_correction p t
    (fun a => Core.G (Core.K0 p t) α a a) (fun _ => 1) α
    ht htsum hn (fun _ => le_rfl) hnorm i).2.2
  simpa only [div_one] using h

end FixedPoints.Proofs.Core.G_diag_gt
