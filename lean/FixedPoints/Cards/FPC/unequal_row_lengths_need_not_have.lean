-- generated from card 01a12a3b-2481-7430-9a7b-7365f1d36231
-- statement-hash: sha256v2:cbfd09fab8e1f9e082b7f8bc757f89e5818d0c440179700cb823d4952aaff4b0
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.unequal_row_lengths_need_not_have

open Matrix

namespace FixedPoints.FPC

theorem unequal_row_lengths_need_not_have :
    ∀ (_hcStar : ∃! c : ℝ,
        (121 / 1000 < c ∧ c < 122 / 1000) ∧
          33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0),
      (fun (c : ℝ) =>
        (fun (a b : Fin 2 → ℝ) =>
          (fun (X : Matrix (Fin 4) (Fin 2) ℝ) =>
            (fun (d : Fin 4 → ℝ) =>
              (121 / 1000 < c ∧ c < 122 / 1000) ∧
              33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 ∧
              FPC.W c ∈ FixedPointSet 4 ∧
              pearson (FPC.W c) = FPC.W c ∧
              (FPC.W c).rank = 2 ∧
              (∀ i, 0 < d i) ∧
              d 1 = d 2 ∧ d 2 = d 3 ∧
              d 1 ^ 2 - d 0 ^ 2 = 2 * (1 - c ^ 2) ∧
              0 < 2 * (1 - c ^ 2) ∧
              X * Xᵀ = FPC.W c ∧
              (∀ i, X i ⬝ᵥ X i = 1) ∧
              Submodule.span ℝ {v : Fin 2 → ℝ | ∃ i : Fin 4, d i = d 0 ∧ v = X i} =
                Submodule.span ℝ ({a} : Set (Fin 2 → ℝ)) ∧
              Submodule.span ℝ {v : Fin 2 → ℝ | ∃ i : Fin 4, d i = d 1 ∧ v = X i} =
                Submodule.span ℝ ({b} : Set (Fin 2 → ℝ)) ∧
              a ⬝ᵥ b = c ∧ 0 < c ∧
              (¬ ∀ u ∈ Submodule.span ℝ ({a} : Set (Fin 2 → ℝ)),
                  ∀ v ∈ Submodule.span ℝ ({b} : Set (Fin 2 → ℝ)), u ⬝ᵥ v = 0) ∧
              ¬ (∀ (p r : ℕ), 2 ≤ p →
                  ∀ R : Matrix (Fin p) (Fin p) ℝ, R ∈ FixedPointSet p →
                  ∀ Y : Matrix (Fin p) (Fin r) ℝ, R = Y * Yᵀ →
                    (∀ i, Y i ⬝ᵥ Y i = 1) →
                  ∀ i j : Fin p, rowLen R i ≠ rowLen R j →
                  ∀ u ∈ Submodule.span ℝ
                    {v : Fin r → ℝ | ∃ k : Fin p, rowLen R k = rowLen R i ∧ v = Y k},
                  ∀ v ∈ Submodule.span ℝ
                    {w : Fin r → ℝ | ∃ k : Fin p, rowLen R k = rowLen R j ∧ w = Y k},
                    u ⬝ᵥ v = 0))
              (rowLen (FPC.W c)))
            ![a, b, b, -b])
          ![1, 0] ![c, Real.sqrt (1 - c ^ 2)])
        FPC.cStar := by exact_reverting @Proofs.FPC.unequal_row_lengths_need_not_have.solution

end FixedPoints.FPC
