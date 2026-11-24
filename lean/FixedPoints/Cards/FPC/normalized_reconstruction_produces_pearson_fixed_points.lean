-- generated from card 01a12a3b-258f-7fb8-9d94-63c076525cc2
-- statement-hash: sha256v2:dff65864026d56efc5126231e3d89212881c9982c8320fed736f7daedf30454e
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.normalized_reconstruction_produces_pearson_fixed_points

open Matrix Filter Topology

namespace FixedPoints.FPC

theorem normalized_reconstruction_produces_pearson_fixed_points :
    ∀ (p r : ℕ) (L : Submodule ℝ (Fin p → ℝ))
        (P : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ)
        (U : Matrix (Fin p) (Fin r) ℝ) (κ : ℝ),
      2 ≤ p → 1 ≤ r → r ≤ p - 1 →
      Module.finrank ℝ L = r → ones p ∉ L →
      IsOrthProj P → range P = L →
      (∀ i, 0 < d i) → diagonal d * P = P * diagonal d →
      Uᵀ * U = 1 → range U = L →
      (Uᵀ * H p * U).PosDef →
      (Uᵀ * diagonal d * U).PosDef →
      (∃ Ystar : Matrix (Fin r) (Fin r) ℝ,
        Tendsto (PosEq.Y (Uᵀ * H p * U) (Uᵀ * diagonal d * U))
          atTop (nhds Ystar)) →
      (∀ i, FPC.reconstruct U (diagonal d) i i = κ) → 0 < κ →
      κ⁻¹ • FPC.reconstruct U (diagonal d) ∈ FixedPointSet p := by exact_reverting @Proofs.FPC.normalized_reconstruction_produces_pearson_fixed_points.solution

end FixedPoints.FPC
