-- generated from card 01a12a3b-2588-7d09-bbd8-83946eb51288
-- statement-hash: sha256v2:aed4d61026d4e0ddca570f6e216d5e5a9605ab7be0593490464f396ffe673e4b
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.FPC.structural_description_rank_two_fixed_points

open Matrix
open scoped BigOperators

namespace FixedPoints.FPC

theorem structural_description_rank_two_fixed_points :
    ∀ (p : ℕ), 3 ≤ p →
      (∀ R : Matrix (Fin p) (Fin p) ℝ,
        (R ∈ FixedPointSet p ∧ (∀ i, 0 < rowLen R i) ∧
          R.rank = 2 ∧ EqualRowLengths R) ↔
        ∃ (θ : Fin p → ℝ) (z : Fin p → ℂ) (x : Matrix (Fin p) (Fin 2) ℝ),
          (∀ j, z j = Complex.exp (Complex.I * (θ j : ℂ))) ∧
          (∀ j, x j = ![Real.cos (θ j), Real.sin (θ j)]) ∧
          (∑ j, z j ^ 2) - (1 / (p : ℂ)) * (∑ j, z j) ^ 2 = 0 ∧
          ‖∑ j, z j‖ < (p : ℝ) ∧
          ∀ i j, R i j = x i ⬝ᵥ x j) ∧
      (∀ R : Matrix (Fin p) (Fin p) ℝ,
        (R ∈ FixedPointSet p ∧ (∀ i, 0 < rowLen R i) ∧
          R.rank = 2 ∧ ¬ EqualRowLengths R) ↔
        ∃ (n₁ n₂ : ℕ) (g : Fin p → Fin 2) (σ : Fin p → ℤ)
          (m₁ m₂ : ℤ) (α β γ k : ℝ),
          0 < n₁ ∧ 0 < n₂ ∧ n₁ + n₂ = p ∧
          (Finset.univ.filter (fun i => g i = 0)).card = n₁ ∧
          (Finset.univ.filter (fun i => g i = 1)).card = n₂ ∧
          (∀ i, σ i = 1 ∨ σ i = -1) ∧
          (∃ i j, g i = g j ∧ σ i = 1 ∧ σ j = -1) ∧
          m₁ = (∑ i ∈ Finset.univ.filter (fun i => g i = 0), σ i) ∧
          m₂ = (∑ i ∈ Finset.univ.filter (fun i => g i = 1), σ i) ∧
          α = (n₁ : ℝ) - (m₁ : ℝ) ^ 2 / (p : ℝ) ∧
          β = (n₂ : ℝ) - (m₂ : ℝ) ^ 2 / (p : ℝ) ∧
          γ = (m₁ : ℝ) * (m₂ : ℝ) / (p : ℝ) ∧
          k = Real.sqrt (α * β - γ ^ 2) ∧
          α ≠ β ∧
          ∃ (a b : Fin 2 → ℝ) (c : ℝ) (x : Matrix (Fin p) (Fin 2) ℝ),
            a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = c ∧
            ((γ = 0 ∧ c = 0) ∨
              (γ ≠ 0 ∧ ∃ q : ℝ,
                0 < q ∧ q < 1 ∧
                |γ| = q / (1 + q ^ 2) * (α + β - k * Real.sqrt (1 - q ^ 2)) ∧
                c = (γ / |γ|) * q)) ∧
            (∀ i, x i = (σ i : ℝ) • (if g i = 0 then a else b)) ∧
            ∀ i j, R i j = x i ⬝ᵥ x j) ∧
      (∀ (n₁ n₂ : ℕ) (g : Fin p → Fin 2) (σ : Fin p → ℤ)
        (m₁ m₂ : ℤ) (α β γ k : ℝ),
        0 < n₁ → 0 < n₂ → n₁ + n₂ = p →
        (Finset.univ.filter (fun i => g i = 0)).card = n₁ →
        (Finset.univ.filter (fun i => g i = 1)).card = n₂ →
        (∀ i, σ i = 1 ∨ σ i = -1) →
        (∃ i j, g i = g j ∧ σ i = 1 ∧ σ j = -1) →
        m₁ = (∑ i ∈ Finset.univ.filter (fun i => g i = 0), σ i) →
        m₂ = (∑ i ∈ Finset.univ.filter (fun i => g i = 1), σ i) →
        α = (n₁ : ℝ) - (m₁ : ℝ) ^ 2 / (p : ℝ) →
        β = (n₂ : ℝ) - (m₂ : ℝ) ^ 2 / (p : ℝ) →
        γ = (m₁ : ℝ) * (m₂ : ℝ) / (p : ℝ) →
        k = Real.sqrt (α * β - γ ^ 2) →
        α ≠ β → γ ≠ 0 →
        ∃! q : ℝ, 0 < q ∧ q < 1 ∧
          |γ| = q / (1 + q ^ 2) * (α + β - k * Real.sqrt (1 - q ^ 2))) := by exact_reverting @Proofs.FPC.structural_description_rank_two_fixed_points.solution

end FixedPoints.FPC
