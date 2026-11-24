-- generated from card 01a1fcca-fd9f-7262-a7e4-1fb48608582d
-- statement-hash: sha256v2:23c6d7d4c563da763ad373661ba95b709383bb4309fc0a23ad5903bd5932c39b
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
import FixedPoints.Proofs.GC4.convergence_antipodal_pair_from_start

open Topology

namespace FixedPoints.GC4

theorem convergence_antipodal_pair_from_start :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
        (hLegal : GC4.IsLegalOrbit R) (hInitial : R 0 ∈ GC4.antipodalSector),
      ∃ L ∈ FixedPointSet 4, Filter.Tendsto R Filter.atTop (nhds L) := by exact_reverting @Proofs.GC4.convergence_antipodal_pair_from_start.solution

end FixedPoints.GC4
