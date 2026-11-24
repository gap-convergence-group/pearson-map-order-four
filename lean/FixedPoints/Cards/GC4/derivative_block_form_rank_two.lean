-- generated from card 01a2067e-72d5-7e1e-b3a3-47b9ca2dce3b
-- statement-hash: sha256v2:25c013b995114c0a3440fd8698f9e2c02171bbe4c675cf7709953841150c238a
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.GC4Angular
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.GC4.curveC
import LeanistCards
import FixedPoints.Proofs.GC4.derivative_block_form_rank_two

open Matrix
open scoped ContDiff

namespace FixedPoints.GC4

theorem derivative_block_form_rank_two :
    ∀ (v₀ : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
      (Dc L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)),
      NaturalDomain (GC4.corrOfVec v₀) → pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ →
      (GC4.corrOfVec v₀).rank = 2 →
      0 < w₀ 0 → w₀ 0 < Real.pi → GC4.eCoord w₀ = 0 → GC4.angChart σ w₀ = v₀ →
      HasFDerivAt (GC4.angChart σ) Dc w₀ →
      HasFDerivAt (fun w => GC4.coordMap (GC4.angChart σ w)) (Dc.comp L) w₀ →
      (∀ z : Fin 6 → ℝ, GC4.eCoord (L z) = 0) ∧
      (∀ x : Fin 3 → ℝ,
        L (Fin.append x (0 : Fin 3 → ℝ)) = Fin.append (GC4.blockA2 L *ᵥ x) (0 : Fin 3 → ℝ)) ∧
      IsUnit (GC4.blockA2 L).det ∧
      (GC4.corrOfVec v₀ ∈ FPC.Orb FPC.Q →
        (GC4.blockA2 L).charpoly =
          (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (3 / Real.sqrt 2))) ∧
      (GC4.corrOfVec v₀ ∈ FPC.Orb (FPC.W FPC.cStar) →
        ∃ η ℓ : ℝ, 0 < η ∧ η < 1 ∧ 1 < ℓ ∧
          (GC4.blockA2 L).charpoly =
            (Polynomial.X - Polynomial.C η) ^ 2 * (Polynomial.X - Polynomial.C ℓ)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → GC4.corrOfVec v₀ ∈ FPC.Orb (GC4.curveC t) →
        (GC4.blockA2 L).charpoly =
          (Polynomial.X - Polynomial.C 1) *
            (Polynomial.X - Polynomial.C (1 + 6 * t ^ 2)) *
            (Polynomial.X - Polynomial.C (2 - 6 * t ^ 2)) ∧
        4 / 3 ≤ 2 - 6 * t ^ 2) := by exact_reverting @Proofs.GC4.derivative_block_form_rank_two.solution

end FixedPoints.GC4
