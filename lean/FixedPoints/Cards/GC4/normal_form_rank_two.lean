-- generated from card 01a2067e-72d6-7912-b1ac-50ca7d5a37a9
-- statement-hash: sha256v2:538e8e483ce519e788c2db5f35a4a3e2fbed96b4d2d3a71431a14e04e7d2e385
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.GC4Angular
import FixedPoints.GC4NormalForm
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Cards.GC4.coordMap
import LeanistCards
import FixedPoints.Proofs.GC4.normal_form_rank_two

open Matrix
open scoped ContDiff

namespace FixedPoints.GC4

theorem normal_form_rank_two :
    ∀ (v₀ : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
      (Dc L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)),
      NaturalDomain (GC4.corrOfVec v₀) → pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ →
      (GC4.corrOfVec v₀).rank = 2 →
      0 < w₀ 0 → w₀ 0 < Real.pi → GC4.eCoord w₀ = 0 → GC4.angChart σ w₀ = v₀ →
      HasFDerivAt (GC4.angChart σ) Dc w₀ →
      HasFDerivAt (fun w => GC4.coordMap (GC4.angChart σ w)) (Dc.comp L) w₀ →
      ∃ (u : ℕ) (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
        (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
        (f : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) (g : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → (Fin u → ℝ))
        (r : ℝ),
        GC4.IsNormalForm σ w₀ L u Q C A f g r := by exact_reverting @Proofs.GC4.normal_form_rank_two.solution

end FixedPoints.GC4
