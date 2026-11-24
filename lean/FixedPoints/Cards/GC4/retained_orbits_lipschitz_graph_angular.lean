-- generated from card 01a2067e-72da-7105-916e-f309d7fa6318
-- statement-hash: sha256v2:c24b0c35718774a7ee3f6174a6caa9804be3340bc41f19ceb4ca4e9c48e8cde5
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.GC4Angular
import FixedPoints.GC4NormalForm
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.normalCoordInv
import LeanistCards
import FixedPoints.Proofs.GC4.retained_orbits_lipschitz_graph_angular

open Matrix
open scoped ContDiff

namespace FixedPoints.GC4

theorem retained_orbits_lipschitz_graph_angular :
    ∀ (v₀ : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
      (Dc L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
      (u : ℕ) (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
      (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
      (f : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) (g : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → (Fin u → ℝ)) (r : ℝ),
      NaturalDomain (GC4.corrOfVec v₀) → pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ →
      (GC4.corrOfVec v₀).rank = 2 →
      0 < w₀ 0 → w₀ 0 < Real.pi → GC4.eCoord w₀ = 0 → GC4.angChart σ w₀ = v₀ →
      HasFDerivAt (GC4.angChart σ) Dc w₀ →
      HasFDerivAt (fun w => GC4.coordMap (GC4.angChart σ w)) (Dc.comp L) w₀ →
      GC4.IsNormalForm σ w₀ L u Q C A f g r →
      ∃ W : Set (Fin 6 → ℝ),
        IsOpen W ∧ v₀ ∈ W ∧ W ⊆ GC4.coordDomain ∧
        W ⊆ GC4.normalCoordInv σ w₀ L Q '' Metric.ball 0 r ∧
        ∃ ψ : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) → (Fin u → ℝ),
          (∃ K : NNReal, LipschitzWith K ψ) ∧ ψ 0 = 0 ∧
          GC4.RetainsOnGraph σ w₀ L Q r W ψ := by exact_reverting @Proofs.GC4.retained_orbits_lipschitz_graph_angular.solution

end FixedPoints.GC4
