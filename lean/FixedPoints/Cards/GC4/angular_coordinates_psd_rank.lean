-- generated from card 01a2067e-72d3-7a46-abee-95b7b1cea920
-- statement-hash: sha256v2:bd35d1c8d16e533b7b2e64b782936beb5c5def98e99fda1bbc51bad15e1e7a5c
-- Do not edit. Change the card and regenerate.
import FixedPoints.GC4Angular
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import LeanistCards
import FixedPoints.Proofs.GC4.angular_coordinates_psd_rank

open Matrix
open scoped ContDiff

namespace FixedPoints.GC4

theorem angular_coordinates_psd_rank :
    ∀ (σ : Equiv.Perm (Fin 4)) (w : Fin 6 → ℝ), w ∈ GC4.angDomain →
      ((GC4.corrOfVec (GC4.angChart σ w)).PosSemidef ↔ (GC4.angE w).PosSemidef) ∧
      (GC4.corrOfVec (GC4.angChart σ w)).rank = 2 + (GC4.angE w).rank ∧
      (((GC4.corrOfVec (GC4.angChart σ w)).PosSemidef ∧
          (GC4.corrOfVec (GC4.angChart σ w)).rank = 2) ↔ GC4.angE w = 0) ∧
      (((GC4.corrOfVec (GC4.angChart σ w)).PosSemidef ∧
          (GC4.corrOfVec (GC4.angChart σ w)).rank = 3) ↔
        ((GC4.angE w).PosSemidef ∧ (GC4.angE w).rank = 1)) := by exact_reverting @Proofs.GC4.angular_coordinates_psd_rank.solution

end FixedPoints.GC4
