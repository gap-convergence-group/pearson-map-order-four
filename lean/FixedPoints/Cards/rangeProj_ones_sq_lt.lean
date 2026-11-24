-- generated from card 01a0dd3e-21bf-757d-b678-b1d59bd7987c
-- statement-hash: sha256v2:bdb02051f11a1cd652e262efa783d138b6ed7a14490f0d4d379772ad7a7be564
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.rangeProj_ones_sq_lt

open Matrix Filter Topology

namespace FixedPoints

theorem rangeProj_ones_sq_lt :
    ∀ {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) (hPR : range P = range R), ones p ∉ range R ↔ (P *ᵥ ones p) ⬝ᵥ (P *ᵥ ones p) < p := by exact_reverting @Proofs.rangeProj_ones_sq_lt.solution

end FixedPoints
