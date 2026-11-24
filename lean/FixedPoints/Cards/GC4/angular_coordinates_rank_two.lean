-- generated from card 01a2067e-72d2-7846-aab8-b3c3764e6b26
-- statement-hash: sha256v2:a0ffe6200243aaa59c6b3dcd8fe319682032733978cb0ce0c4cb9e4dcc0521f3
-- Do not edit. Change the card and regenerate.
import FixedPoints.GC4Angular
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import LeanistCards
import FixedPoints.Proofs.GC4.angular_coordinates_rank_two

open Matrix
open scoped ContDiff

namespace FixedPoints.GC4

theorem angular_coordinates_rank_two :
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
            GC4.schurTail (GC4.angR w) = GC4.angE w := by exact_reverting @Proofs.GC4.angular_coordinates_rank_two.solution

end FixedPoints.GC4
