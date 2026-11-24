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
import FixedPoints.Cards.GC4.global_convergence_order_four
import FixedPoints.Helpers.N4.Assemble
open Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.convergence_antipodal_pair_from_start

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hLegal : GC4.IsLegalOrbit R) (hInitial : R 0 ∈ GC4.antipodalSector),
  ∃ L ∈ FixedPointSet 4, Filter.Tendsto R Filter.atTop (nhds L) := by
  intro R hLegal _
  obtain ⟨S, L, h₀, hS, hL, hfixed, hlim⟩ :=
    FixedPoints.GC4.global_convergence_order_four (R 0) (hLegal.1 0)
  have hSR : S = R := by
    funext k
    induction k with
    | zero => exact h₀
    | succ k ih => rw [hS.2 k, hLegal.2 k, ih]
  exact ⟨L, FixedPoints.Helpers.N4Assemble.mem_fixedPointSet_of_pearson_eq L hL hfixed,
    hSR ▸ hlim⟩

end FixedPoints.Proofs.GC4.convergence_antipodal_pair_from_start
