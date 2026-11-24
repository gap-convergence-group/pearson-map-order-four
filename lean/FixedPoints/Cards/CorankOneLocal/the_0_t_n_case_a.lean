-- generated from card 01a0e698-bfaf-730f-aa30-19e4c6cd73b0
-- statement-hash: sha256v2:818b23ddcaa193483ea53be20ea13c7a78052b62e4fe8f265301a1e4fb6028aa
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.CorankOneLocal.the_0_t_n_case_a

open Matrix
open scoped BigOperators

namespace FixedPoints.CorankOneLocal

theorem the_0_t_n_case_a :
    ∀ (n : ℕ) (g α t : ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      2 ≤ n →
      α < g →
      0 < α →
      g + ((n : ℝ) - 2) * α = (n : ℝ) →
      0 < t →
      t ≤ (n : ℝ) →
      (n : ℝ) * (g - α) ≤ g * t →
      IsOrthProj P →
      P.rank = n - 1 →
      (∑ i : Fin n, ((P *ᵥ ones n) i) ^ 2) = t →
      (∀ i : Fin n,
        α * P i i + (g - α) * ((P *ᵥ ones n) i / Real.sqrt t) ^ 2 = 1) →
      t < (n : ℝ) →
      ∃ (m k : ℕ) (h J : ℝ) (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
        k < m ∧ 1 ≤ k ∧ m + k = n ∧
        1 < h ∧ h < (m : ℝ) / (k : ℝ) ∧
        (∀ i : Fin n,
          u (σ i) = (1 / Real.sqrt ((m : ℝ) + (k : ℝ) * h ^ 2)) *
            (if i.val < m then 1 else -h)) ∧
        P = 1 - vecMulVec u u ∧
        t = ((m : ℝ) * (k : ℝ) * (1 + h) ^ 2) /
          ((m : ℝ) + (k : ℝ) * h ^ 2) ∧
        J = ((m : ℝ) * (k : ℝ) * (h ^ 2 - 1)) /
          ((m : ℝ) ^ 2 - (k : ℝ) ^ 2 * h ^ 2) ∧
        α = (n : ℝ) / ((n : ℝ) - 1 + J) ∧
        α = ((m : ℝ) ^ 2 - (k : ℝ) ^ 2 * h ^ 2) /
          ((m : ℝ) * ((m : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1) * h ^ 2) ∧
        g = (n : ℝ) - ((n : ℝ) - 2) * α := by exact_reverting @Proofs.CorankOneLocal.the_0_t_n_case_a.solution

end FixedPoints.CorankOneLocal
