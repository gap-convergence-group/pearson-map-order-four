-- generated from card 01a12a3b-2449-7244-9953-1d7217ff4290
-- statement-hash: sha256v2:b200d79f90fd514edf9282c90e81a7d3da7d0a60f72874c197cecc503d08eb3d
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import LeanistCards
import FixedPoints.Proofs.FPC.squared_cross_entry_certificate_coupled_representative

open Matrix Polynomial

namespace FixedPoints.FPC

theorem squared_cross_entry_certificate_coupled_representative :
    ∀ (hroot : ∃! c : ℝ,
        (121 / 1000 < c ∧ c < 122 / 1000) ∧
          33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0),
      (fun S : ℝ → Matrix (Fin 4) (Fin 4) ℝ =>
        (∀ j : Fin 4, j ≠ 0 →
          ∃ f : ℝ[X],
            (∀ c : ℝ, f.eval c =
              S c 0 j ^ 2 - c ^ 2 * S c 0 0 * S c j j) ∧
            f % (33 * X ^ 4 - 28 * X ^ 3 + 166 * X ^ 2 - 28 * X + 1) = 0) ∧
        (∀ c : ℝ, 121 / 1000 < c → c < 122 / 1000 →
          0 < c ∧ 0 < 1 - c ^ 2 ∧ 0 < 7 * c / 2 - (1 + c ^ 2) / 4) ∧
        (∀ j : Fin 4, j ≠ 0 →
          S FPC.cStar 0 j /
              Real.sqrt (S FPC.cStar 0 0 * S FPC.cStar j j) =
            FPC.W FPC.cStar 0 j))
        (fun c => FPC.W c * H 4 * FPC.W c) := by exact_reverting @Proofs.FPC.squared_cross_entry_certificate_coupled_representative.solution

end FixedPoints.FPC
