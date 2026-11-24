-- generated from card 01a1fcca-fdae-794d-8b19-946252a3a218
-- statement-hash: sha256v2:e7ed22afeb99bdeb29c7cff4c1d62ad8edf27f0b0c2cac8726362b4be841844f
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.FPCDefs
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.U
import LeanistCards
import FixedPoints.Proofs.GC4.volume_equality_iff_type_q

open Matrix

namespace FixedPoints.GC4

theorem volume_equality_iff_type_q :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      (∀ k, (R k).rank = 3) →
      (∀ k, ∃ w : Fin 4 → ℝ,
        LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
        GC4.HasPositiveSupport w 3 ∧ w 3 = 0) →
      ∀ k : ℕ,
        GC4.supportThreeVolume (R (k + 1)) ≤ GC4.supportThreeVolume (R k) ∧
        (GC4.supportThreeVolume (R (k + 1)) = GC4.supportThreeVolume (R k) ↔
          R k ∈ FPC.Orb FPC.U) := by exact_reverting @Proofs.GC4.volume_equality_iff_type_q.solution

end FixedPoints.GC4
