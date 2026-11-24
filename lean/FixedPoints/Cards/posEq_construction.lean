-- generated from card 01a0dd3e-220a-7473-b468-44d2882a926a
-- statement-hash: sha256v2:bcc3ca61e8656b84624219c775b57a9f9595b21ba4017dcd8daef868ccaaa065
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.posEq_construction

open Matrix Filter Topology
open scoped MatrixOrder

namespace FixedPoints

theorem posEq_construction :
    ∀ {m : ℕ} (K E : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosDef) (hE : E.PosDef), ∃ Yst : Matrix (Fin m) (Fin m) ℝ, Tendsto (PosEq.Y K E) atTop (𝓝 Yst) ∧ (PosEq.G K Yst).PosDef ∧ PosEq.G K Yst * K * PosEq.G K Yst = E * PosEq.G K Yst * E := by exact_reverting @Proofs.posEq_construction.solution

end FixedPoints
