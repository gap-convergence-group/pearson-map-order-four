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
import FixedPoints.Cards.GC4.volume_monotonicity
import FixedPoints.Cards.GC4.rank_three_fixed_points_by_kernel
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.volume_equality_iff_type_q

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k, (R k).rank = 3) →
  (∀ k, ∃ w : Fin 4 → ℝ,
    LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
    GC4.HasPositiveSupport w 3 ∧ w 3 = 0) →
  ∀ k : ℕ,
    GC4.supportThreeVolume (R (k + 1)) ≤ GC4.supportThreeVolume (R k) ∧
    (GC4.supportThreeVolume (R (k + 1)) = GC4.supportThreeVolume (R k) ↔
      R k ∈ FPC.Orb FPC.U) := by
  intro R hlegal hrank hsupport k
  obtain ⟨hle, heq⟩ :=
    FixedPoints.GC4.volume_monotonicity R hlegal hrank hsupport k
  refine ⟨hle, fun h => (heq h).2, ?_⟩
  intro hU
  have hfixed := (FixedPoints.GC4.rank_three_fixed_points_by_kernel (R k)).2.mpr
    (Or.inr (Or.inl hU))
  rw [hlegal.2 k, hfixed.2.1]

end FixedPoints.Proofs.GC4.volume_equality_iff_type_q
