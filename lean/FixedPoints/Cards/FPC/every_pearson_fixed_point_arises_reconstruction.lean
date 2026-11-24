-- generated from card 01a12a3b-2592-7fe0-9f47-ae6941f70a6e
-- statement-hash: sha256v2:3d4f21af5aec86ead60aca358af6f36bb1c7ee660210fc037aa973660284ca75
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.FPC.every_pearson_fixed_point_arises_reconstruction

open Matrix Topology

namespace FixedPoints.FPC

theorem every_pearson_fixed_point_arises_reconstruction :
    ∀ (p : ℕ), 2 ≤ p →
      (∀ R : Matrix (Fin p) (Fin p) ℝ, R ∈ FixedPointSet p →
        1 ≤ R.rank ∧ R.rank ≤ p - 1 ∧
        ones p ∉ range R ∧ (∀ i, 0 < rowLen R i) ∧
        ∃ (U : Matrix (Fin p) (Fin R.rank) ℝ)
          (Ystar : Matrix (Fin R.rank) (Fin R.rank) ℝ),
          Uᵀ * U = 1 ∧ range U = range R ∧
          D R * (U * Uᵀ) = (U * Uᵀ) * D R ∧
          Filter.Tendsto
            (PosEq.Y (Uᵀ * H p * U) (Uᵀ * D R * U))
            Filter.atTop (nhds Ystar) ∧
          U * PosEq.G (Uᵀ * H p * U) Ystar * Uᵀ = R ∧
          ∀ i, (U * PosEq.G (Uᵀ * H p * U) Ystar * Uᵀ) i i = 1) ∧
      FixedPointSet p =
        {R : Matrix (Fin p) (Fin p) ℝ |
          ∃ (r : ℕ) (U : Matrix (Fin p) (Fin r) ℝ)
            (d : Fin p → ℝ) (κ : ℝ)
            (Ystar : Matrix (Fin r) (Fin r) ℝ),
            1 ≤ r ∧ r ≤ p - 1 ∧ Uᵀ * U = 1 ∧
            ones p ∉ range U ∧ (∀ i, 0 < d i) ∧
            diagonal d * (U * Uᵀ) = (U * Uᵀ) * diagonal d ∧
            Filter.Tendsto
              (PosEq.Y (Uᵀ * H p * U) (Uᵀ * diagonal d * U))
              Filter.atTop (nhds Ystar) ∧
            0 < κ ∧
            (∀ i, (U * PosEq.G (Uᵀ * H p * U) Ystar * Uᵀ) i i = κ) ∧
            R = κ⁻¹ • (U * PosEq.G (Uᵀ * H p * U) Ystar * Uᵀ)} := by exact_reverting @Proofs.FPC.every_pearson_fixed_point_arises_reconstruction.solution

end FixedPoints.FPC
