-- generated from card 01a12a3b-2470-778f-b620-66b702685b14
-- statement-hash: sha256v2:807c2d48781107afeaddd8cc9feaf64f79407caf383f99ea97d2348462451a88
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.convergence_reconstruction_iteration

open Matrix Filter Topology
open scoped MatrixOrder

namespace FixedPoints.FPC

theorem convergence_reconstruction_iteration :
    ∀ (p r : ℕ) (L : Submodule ℝ (Fin p → ℝ))
      (P D : Matrix (Fin p) (Fin p) ℝ) (U : Matrix (Fin p) (Fin r) ℝ)
      (K E B : Matrix (Fin r) (Fin r) ℝ),
      2 ≤ p → 1 ≤ r → r ≤ p - 1 →
      Module.finrank ℝ L = r → ones p ∉ L →
      IsOrthProj P → FixedPoints.range P = L →
      D = diagonal (fun i => D i i) → (∀ i, 0 < D i i) → D * P = P * D →
      Uᵀ * U = 1 → FixedPoints.range U = L →
      K = Uᵀ * H p * U → E = Uᵀ * D * U → B = PosEq.Bmat K E →
      K.PosDef ∧ E.PosDef ∧
      PosEq.Y K E 0 = 1 ∧
      (∀ n : ℕ, PosEq.Y K E (n + 1) = CFC.sqrt (B * PosEq.Y K E n * Bᵀ)) ∧
      ∃ Ystar : Matrix (Fin r) (Fin r) ℝ,
        Ystar.PosDef ∧ Ystar ^ 2 = B * Ystar * Bᵀ ∧
        (∀ Z : Matrix (Fin r) (Fin r) ℝ,
          Z.PosDef → Z ^ 2 = B * Z * Bᵀ → Z = Ystar) ∧
        Tendsto (PosEq.Y K E) atTop (𝓝 Ystar) ∧
        FPC.reconstruct U D = U * PosEq.G K Ystar * Uᵀ := by exact_reverting @Proofs.FPC.convergence_reconstruction_iteration.solution

end FixedPoints.FPC
