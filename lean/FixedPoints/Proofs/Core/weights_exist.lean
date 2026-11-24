import FixedPoints.Defs
import FixedPoints.Helpers.WeightsViaBrouwer
import Leanist.Topology.BrouwerBox
open FixedPoints.Core
namespace FixedPoints.Proofs.Core.weights_exist

/-- `thm:weights-exist`: the conditional theorem `Helpers.weights_exist_of_brouwer`, discharged with
Brouwer's fixed-point theorem on a box (`Leanist.brouwer_box`, vendored from danlyng/Econlib). -/
theorem solution :
    ∀ (m p : ℕ) (t n r : Fin m → ℝ),
      (∀ a, 0 < t a) →
      (∑ a, t a) < (p : ℝ) →
      (∀ a, 0 < n a) →
      (∀ a, 1 ≤ r a) →
      ∃ α : Fin m → ℝ, Core.Normalized (Core.K0 p t) n r α :=
  Helpers.weights_exist_of_brouwer (fun m lo hi hle f hf hmaps => Leanist.brouwer_box m lo hi hle f hf hmaps)

end FixedPoints.Proofs.Core.weights_exist
