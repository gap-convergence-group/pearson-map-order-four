-- generated from card 01a0e698-bfc8-7723-9780-dcab7e8d2e22
-- statement-hash: sha256v2:c6a1b2af74d5789b99a78c1c094d08b0bc247bf2df0fb4a099ac03b528f0ed02
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.EqualWeightMerging.finiteness_of_repeated_weight_order_three

open scoped BigOperators

namespace FixedPoints.EqualWeightMerging

theorem finiteness_of_repeated_weight_order_three :
    ∀ (p : ℕ) (n r t : Fin 3 → ℝ),
      (∀ i, 0 < n i) →
      (∀ i, 1 ≤ r i) →
      (∀ i, 0 < t i) →
      (∑ i, t i) < (p : ℝ) →
      (∀ (α : Fin 3 → ℝ), (∀ i, 0 < α i) →
        ((Core.Normalized (Core.K0 p t) n r α ∧
            ∃ i j : Fin 3, i ≠ j ∧ α i = α j) ↔
          ∃ (m : ℕ) (b : Fin 3 → Fin m) (γ N R T : Fin m → ℝ),
            1 ≤ m ∧ m ≤ 2 ∧
            Function.Surjective b ∧ Function.Injective γ ∧
            (∀ a, 0 < γ a) ∧
            (∀ i, α i = γ (b i)) ∧
            (∀ a,
              N a = ∑ i : Fin 3, if b i = a then n i else 0) ∧
            (∀ a,
              R a = ∑ i : Fin 3, if b i = a then r i else 0) ∧
            (∀ a,
              T a = ∑ i : Fin 3, if b i = a then t i else 0) ∧
            (∀ a, 0 < T a) ∧ (∑ a, T a) < (p : ℝ) ∧
            Core.Normalized (Core.K0 p T) N R γ ∧
            (∀ i : Fin 3,
              γ (b i) * (r i - (t i / T (b i)) * R (b i)) =
                n i - (t i / T (b i)) * N (b i)))) ∧
      Set.Finite {α : Fin 3 → ℝ |
        (∀ i, 0 < α i) ∧
        Core.Normalized (Core.K0 p t) n r α ∧
        ∃ i j : Fin 3, i ≠ j ∧ α i = α j} := by exact_reverting @Proofs.EqualWeightMerging.finiteness_of_repeated_weight_order_three.solution

end FixedPoints.EqualWeightMerging
