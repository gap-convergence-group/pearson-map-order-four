-- generated from card 01a12a3b-243c-7a96-96da-1634fe813593
-- statement-hash: sha256v2:f24372d0ff119c55ee36104c8d90c9fd447a9081b624402b4779078b482977b1
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import LeanistCards
import FixedPoints.Proofs.FPC.isolating_intervals_coupled_quartic

open Polynomial

namespace FixedPoints.FPC

theorem isolating_intervals_coupled_quartic :
    ∀ (P : ℝ[X]),
      P = C 33 * X ^ 4 - C 28 * X ^ 3 + C 166 * X ^ 2 - C 28 * X + C 1 →
      (∃! c : ℝ, (51 / 1000 < c ∧ c < 52 / 1000) ∧ P.eval c = 0) ∧
      (∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧ P.eval c = 0) := by exact_reverting @Proofs.FPC.isolating_intervals_coupled_quartic.solution

end FixedPoints.FPC
