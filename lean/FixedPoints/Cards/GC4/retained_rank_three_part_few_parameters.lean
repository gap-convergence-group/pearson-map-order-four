-- generated from card 01a2067e-72db-7776-87ed-e32a587f98a2
-- statement-hash: sha256v2:d4634f564721b0d9a1451b44d24f4d11e5a459bea7f8e52b477d6f683b3a1878
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.GC4Angular
import FixedPoints.GC4NormalForm
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.normalCoordInv
import FixedPoints.Cards.GC4.retainedRankThree
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.GC4.curveC
import LeanistCards
import FixedPoints.Proofs.GC4.retained_rank_three_part_few_parameters

open Matrix
open scoped ContDiff

namespace FixedPoints.GC4

theorem retained_rank_three_part_few_parameters :
    ∀ (v₀ : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
      (Dc L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
      (u : ℕ) (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
      (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
      (f : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) (g : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → (Fin u → ℝ)) (r : ℝ)
      (W : Set (Fin 6 → ℝ)) (ψ : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) → (Fin u → ℝ)),
      NaturalDomain (GC4.corrOfVec v₀) → pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ →
      (GC4.corrOfVec v₀).rank = 2 →
      0 < w₀ 0 → w₀ 0 < Real.pi → GC4.eCoord w₀ = 0 → GC4.angChart σ w₀ = v₀ →
      HasFDerivAt (GC4.angChart σ) Dc w₀ →
      HasFDerivAt (fun w => GC4.coordMap (GC4.angChart σ w)) (Dc.comp L) w₀ →
      GC4.IsNormalForm σ w₀ L u Q C A f g r →
      IsOpen W → v₀ ∈ W → W ⊆ GC4.coordDomain →
      W ⊆ GC4.normalCoordInv σ w₀ L Q '' Metric.ball 0 r →
      (∃ K : NNReal, LipschitzWith K ψ) → ψ 0 = 0 →
      GC4.RetainsOnGraph σ w₀ L Q r W ψ →
      {x : Fin 6 → ℝ | ∃ p ∈ Metric.ball (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) r,
          x = GC4.normalCoordInv σ w₀ L Q p ∧ p.2 = ψ p.1 ∧
          (GC4.symTwo p.1.2).PosSemidef ∧ (GC4.symTwo p.1.2).rank = 1} = GC4.rankThreeParam σ w₀ L Q ψ '' GC4.rankThreeParamDom ψ r ∧
      LocallyLipschitzOn (GC4.rankThreeParamDom ψ r) (GC4.rankThreeParam σ w₀ L Q ψ) ∧
      (3 - u) + 2 < 5 ∧
      GC4.retainedRankThree W ⊆ GC4.rankThreeParam σ w₀ L Q ψ '' GC4.rankThreeParamDom ψ r ∧
      (GC4.corrOfVec v₀ ∈ FPC.Orb (GC4.curveC 0) →
        (GC4.blockA2 L).charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 * (Polynomial.X - Polynomial.C 2) ∧
        u = 1 ∧
        ∃ (S : ℕ → Set (Fin 4 → ℝ)) (Γ' : ℕ → (Fin 4 → ℝ) → (Fin 6 → ℝ)) (K : ℕ → NNReal),
          (∀ n, LipschitzOnWith (K n) (Γ' n) (S n)) ∧ GC4.retainedRankThree W ⊆ ⋃ n, Γ' n '' S n) := by exact_reverting @Proofs.GC4.retained_rank_three_part_few_parameters.solution

end FixedPoints.GC4
