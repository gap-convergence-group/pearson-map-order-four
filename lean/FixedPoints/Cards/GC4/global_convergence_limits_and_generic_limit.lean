-- generated from card 01a236fc-469d-7e06-b324-bfa3d125ab3f
-- statement-hash: sha256v2:93f6001b4594301d113d888059e32f8dd577be82b62d9ea8ed86ea30f5063002
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.FPC.T
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.V
import LeanistCards
import FixedPoints.Proofs.GC4.global_convergence_limits_and_generic_limit

open Matrix Filter Topology

namespace FixedPoints.GC4

theorem global_convergence_limits_and_generic_limit :
    ∀ (_ : Unit),
      (∀ R₀ : Matrix (Fin 4) (Fin 4) ℝ, NaturalDomain R₀ →
        ∃ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ),
          R 0 = R₀ ∧ GC4.IsLegalOrbit R ∧ NaturalDomain M ∧ pearson M = M ∧
            Tendsto R atTop (𝓝 M) ∧
          (M ∈ GC4.SignFixed ∨ M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) ∨ M ∈ FPC.A ∨
            M ∈ FPC.Orb FPC.V ∨ M ∈ FPC.Orb FPC.U ∨ M = FPC.T)) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ,
        (NaturalDomain M ∧ pearson M = M) ↔
          (M ∈ GC4.SignFixed ∨ M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) ∨ M ∈ FPC.A ∨
            M ∈ FPC.Orb FPC.V ∨ M ∈ FPC.Orb FPC.U ∨ M = FPC.T)) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ,
        (M ∈ GC4.SignFixed → M.rank = 1) ∧
        (M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) ∨ M ∈ FPC.A → M.rank = 2) ∧
        (M ∈ FPC.Orb FPC.V ∨ M ∈ FPC.Orb FPC.U ∨ M = FPC.T → M.rank = 3)) ∧
      ((3 / 25 < FPC.cStar ∧ FPC.cStar < 1 / 8) ∧
        14 * FPC.cStar - 1 - FPC.cStar ^ 2 =
          4 * Real.sqrt 2 * FPC.cStar * Real.sqrt (1 - FPC.cStar ^ 2) ∧
        ∀ r : ℝ, 3 / 25 < r → r < 1 / 8 →
          14 * r - 1 - r ^ 2 = 4 * Real.sqrt 2 * r * Real.sqrt (1 - r ^ 2) → r = FPC.cStar) ∧
      MeasureTheory.volume
        {v : Fin 6 → ℝ | NaturalDomain (GC4.corrOfVec v) ∧
          ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ, GC4.IsLegalOrbit R → R 0 = GC4.corrOfVec v →
            ¬ ((∃ S : Matrix (Fin 4) (Fin 4) ℝ, S ∈ GC4.SignFixed ∧ Tendsto R atTop (𝓝 S)) ∧
              ∀ k : ℕ, 1 ≤ k → (R k).rank = 3)} = 0 := by exact_reverting @Proofs.GC4.global_convergence_limits_and_generic_limit.solution

end FixedPoints.GC4
