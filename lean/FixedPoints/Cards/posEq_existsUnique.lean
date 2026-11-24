-- generated from card 01a0dd3e-21e9-70b0-92da-00e2ff251bbb
-- statement-hash: sha256v2:f8fc9d5fc423697d2b8b1c1cca9b18f16165b354c31536002dc2c6e1ec4adc8f
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.posEq_existsUnique

open Matrix Filter Topology
open scoped MatrixOrder

namespace FixedPoints

theorem posEq_existsUnique :
    ∀ {m : ℕ} (K E : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosDef) (hE : E.PosDef), ∃! G : Matrix (Fin m) (Fin m) ℝ, G.PosDef ∧ G * K * G = E * G * E := by exact_reverting @Proofs.posEq_existsUnique.solution

end FixedPoints
