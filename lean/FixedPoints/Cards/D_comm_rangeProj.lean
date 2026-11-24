-- generated from card 01a0dd3e-2193-7004-88fd-3f34031c6af5
-- statement-hash: sha256v2:3b4fb410b2c6e224c3cd5037f7d9e7991ae943625911badf3d2e120da6bbe1c3
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.D_comm_rangeProj

open Matrix Filter Topology

namespace FixedPoints

theorem D_comm_rangeProj :
    ∀ {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R ∈ FixedPointSet p) (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) (hPR : range P = range R), D R * P = P * D R := by exact_reverting @Proofs.D_comm_rangeProj.solution

end FixedPoints
