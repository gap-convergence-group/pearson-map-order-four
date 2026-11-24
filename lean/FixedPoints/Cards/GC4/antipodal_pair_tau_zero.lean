-- generated from card 01a1fcca-fda2-7756-8b29-a782ac24aa3f
-- statement-hash: sha256v2:6d2188b4e9fa590a779073229117d11f28b509ac5b03bb580a520730138a8224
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
import FixedPoints.Proofs.GC4.antipodal_pair_tau_zero

namespace FixedPoints.GC4

theorem antipodal_pair_tau_zero :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) (a₀ b₀ c₀ : ℝ),
      GC4.IsLegalOrbit R →
      R 0 ∈ GC4.antipodalSector →
      (R 0).submatrix π π = GC4.antipodalForm a₀ b₀ c₀ →
      GC4.antipodalMax a₀ b₀ = 0 →
      (∀ k : ℕ, GC4.antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)) = 0) ∧
      (c₀ < 1 / 3 →
        ∃ L ∈ FixedPointSet 4,
          Filter.Tendsto R Filter.atTop (nhds L) ∧
            L.submatrix π π = GC4.antipodalForm 0 0 (-1) ∧
            GC4.IsSquareConfig L ∧ L ∈ FPC.A ∧ L.rank = 2) ∧
      (c₀ = 1 / 3 →
        R 0 ∈ FPC.Orb FPC.V ∧ GC4.IsStationary R ∧ (∀ k : ℕ, R k = R 0)) ∧
      (c₀ > 1 / 3 →
        ∃ L ∈ FixedPointSet 4,
          Filter.Tendsto R Filter.atTop (nhds L) ∧
            L.submatrix π π = GC4.antipodalForm 0 0 1 ∧ L ∈ FPC.Orb FPC.Q) := by exact_reverting @Proofs.GC4.antipodal_pair_tau_zero.solution

end FixedPoints.GC4
