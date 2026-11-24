-- generated from card 01a1fcca-fdac-7401-8f90-4ba0020f7bc7
-- statement-hash: sha256v2:fe06b0f45f2d5996549e2762eb9639180e1acafce28c6de3bcca8bbff6f7e548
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
import FixedPoints.Proofs.GC4.antipodal_pair_rank_three_limit_iff

namespace FixedPoints.GC4

theorem antipodal_pair_rank_three_limit_iff :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      R 0 ∈ GC4.antipodalSector →
      Filter.Tendsto R Filter.atTop (nhds L) →
      (L.rank = 3 ↔ R 0 ∈ FPC.Orb FPC.V) ∧
        (R 0 ∈ FPC.Orb FPC.V → ∀ k : ℕ, R k = R 0) := by exact_reverting @Proofs.GC4.antipodal_pair_rank_three_limit_iff.solution

end FixedPoints.GC4
