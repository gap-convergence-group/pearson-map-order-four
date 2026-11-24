-- generated from card 01a1fcca-fda5-7aab-aa21-d5389364ca72
-- statement-hash: sha256v2:f947fcd4d1e30baf75821075c4983d3156e9306765efebc672888ee2a9f2dd1d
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
import FixedPoints.Proofs.GC4.antipodal_pair_tau_interior

open Topology

namespace FixedPoints.GC4

theorem antipodal_pair_tau_interior :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) (a₀ b₀ c₀ : ℝ),
      GC4.IsLegalOrbit R →
      R 0 ∈ GC4.antipodalSector →
      (R 0).submatrix π π = GC4.antipodalForm a₀ b₀ c₀ →
      0 < GC4.antipodalMax a₀ b₀ →
      GC4.antipodalMax a₀ b₀ < 1 →
      (∀ k : ℕ, GC4.antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)) <
          GC4.antipodalMax (R (k + 1) (π 0) (π 2)) (R (k + 1) (π 0) (π 3))) ∧
        Filter.Tendsto (fun k => GC4.antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)))
          Filter.atTop (nhds (1 : ℝ)) ∧
        ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
          Filter.Tendsto R Filter.atTop (nhds L) ∧
          (L ∈ FPC.Orb (FPC.W FPC.cStar) ∨ L ∈ GC4.SignFixed) := by exact_reverting @Proofs.GC4.antipodal_pair_tau_interior.solution

end FixedPoints.GC4
