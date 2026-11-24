-- generated from card 01a1a024-3499-79d5-9d59-d2a5004380c0
-- statement-hash: sha256v2:44d11a7441ae2827960bb2762b45de503ccbc1b0132138ff2591d29fbf4eb45e
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.SignFixed
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def IsSignTrap :
    Matrix (Fin 4) (Fin 4) ℝ → Set (Matrix (Fin 4) (Fin 4) ℝ) → Prop :=
    fun S N =>
      S ∈ SignFixed ∧
        (∃ U : Set (Matrix (Fin 4) (Fin 4) ℝ),
          IsOpen U ∧ S ∈ U ∧ U ∩ CFP.CorrelationMatrices 4 ⊆ N) ∧
        (∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
          IsLegalOrbit R → (∃ k, R k ∈ N) → Filter.Tendsto R Filter.atTop (nhds S)) ∧
        ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
          IsLegalOrbit R → ∀ k, R k ∈ N → ∀ j, k ≤ j → R j ∈ N

end FixedPoints.GC4
