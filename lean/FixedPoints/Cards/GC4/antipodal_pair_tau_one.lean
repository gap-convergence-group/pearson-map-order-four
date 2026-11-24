-- generated from card 01a1fcca-fda8-7009-b734-51f5ac8cbc0f
-- statement-hash: sha256v2:ccd4e86060db8691fc94b95014c7465337f62ce62cd62a62dbf38a9390bb73eb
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
import FixedPoints.Proofs.GC4.antipodal_pair_tau_one

open Matrix Topology

namespace FixedPoints.GC4

theorem antipodal_pair_tau_one :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) (a₀ b₀ c₀ : ℝ),
      GC4.IsLegalOrbit R →
      R 0 ∈ GC4.antipodalSector →
      (R 0).submatrix π π = GC4.antipodalForm a₀ b₀ c₀ →
      GC4.antipodalMax a₀ b₀ = 1 →
      (R 0).rank ≤ 2 ∧
        (∀ k : ℕ, GC4.antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)) = 1) ∧
        ((R 0 ∈ FPC.Orb (FPC.W FPC.cStar) ∨ R 0 ∈ GC4.SignFixed) → GC4.IsStationary R) ∧
        (¬(R 0 ∈ FPC.Orb (FPC.W FPC.cStar) ∨ R 0 ∈ GC4.SignFixed) →
          ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
          L ∈ GC4.SignFixed ∧ Filter.Tendsto R Filter.atTop (nhds L)) := by exact_reverting @Proofs.GC4.antipodal_pair_tau_one.solution

end FixedPoints.GC4
