import FixedPoints.GC4Angular
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Helpers.N4.Angular

/-! Proof of card `angular_coordinates_rank_two` (01a2067e-72d2).

Manuscript `global_convergence_n4`, L3979–L4013; the lemmas are in
`FixedPoints.Helpers.N4.Angular`.

* Part (A), L3981: a positive semidefinite correlation matrix of rank two has an entry `R₀ⱼ` with
  `R₀ⱼ² < 1` (`exists_entry_sq_lt_one`); relabel by swapping `1` and `j` so that the first two
  Gram rows are independent, put `θ₂ = arccos R₀₁ ∈ (0, π)` (rotation to `(1, 0)`, reflection to
  `sin θ₂ > 0`), and read `θ₃`, `θ₄` off the rows of `V`, which are unit vectors because the
  Schur complement vanishes at rank two (`exists_chart_point`); then `E = 0`.
* Part (B), L4005–L4013: `U` is invertible on `angDomain` (`det U = sin θ₂`); the inverse
  `G = ginv ∘ (relabel by σ)` takes `θ₂ = arccos R₁₂`, `V = R_{34,12} U^{-T}`, the angles of the
  rows of `V` on branches centred at `w₀ 1`, `w₀ 2`, and `E = R_{34,34} - V Vᵀ` (`ginv`,
  `ginv_angR`, `angR_ginv`). Both maps are `C^ω`, hence analytic (`contDiffAt_angChart`,
  `contDiffAt_G`), and give the open partial homeomorphism `chart` (`exists_local_chart`).
-/

open Matrix
open scoped ContDiff

namespace FixedPoints.Proofs.GC4.angular_coordinates_rank_two

open FixedPoints.GC4

theorem solution :
    ∀ v₀ : Fin 6 → ℝ,
  (GC4.corrOfVec v₀).PosSemidef → (GC4.corrOfVec v₀).rank = 2 →
  (∃ (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ),
      0 < w₀ 0 ∧ w₀ 0 < Real.pi ∧ GC4.eCoord w₀ = 0 ∧ GC4.angChart σ w₀ = v₀) ∧
  ∀ (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ),
    0 < w₀ 0 → w₀ 0 < Real.pi → GC4.eCoord w₀ = 0 → GC4.angChart σ w₀ = v₀ →
    ∃ e : OpenPartialHomeomorph (Fin 6 → ℝ) (Fin 6 → ℝ),
      w₀ ∈ e.source ∧ e.source ⊆ GC4.angDomain ∧
      Set.EqOn e (GC4.angChart σ) e.source ∧
      AnalyticOnNhd ℝ (GC4.angChart σ) e.source ∧
      AnalyticOnNhd ℝ e.symm e.target ∧
      ∀ w ∈ e.source,
        (∀ i, GC4.angR w i i = 1) ∧
        GC4.corrOfVec (GC4.angChart σ w) = (GC4.angR w).submatrix σ.symm σ.symm ∧
        GC4.schurTail (GC4.angR w) = GC4.angE w := by
  intro v₀ hpsd hrank
  exact ⟨FixedPoints.Helpers.N4Angular.exists_chart_point v₀ hpsd hrank,
    fun σ w₀ h0 hπ hE _ => FixedPoints.Helpers.N4Angular.exists_local_chart σ w₀ h0 hπ hE⟩

end FixedPoints.Proofs.GC4.angular_coordinates_rank_two
