import FixedPoints.Defs
import FixedPoints.Cards.CFP.C
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.D
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.T
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.K4
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.allOnesMatrix
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.clusterSet
import FixedPoints.Cards.GC4.gramOf
import FixedPoints.Cards.GC4.gramScatter
import FixedPoints.Cards.GC4.isolatedFixedPoints
import FixedPoints.Cards.GC4.mu
import FixedPoints.Cards.GC4.nu
import FixedPoints.Cards.GC4.rankTwoFixedSets
import FixedPoints.Cards.GC4.rownorm
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.quantity_mu_as_distance
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.vanishing_mu

theorem solution :
    ∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin n) ℝ),
  R ∈ CFP.CorrelationMatrices 4 →
  GC4.AreGramVectors R Y →
  (GC4.mu R = 0 ↔ (0 : Fin n → ℝ) ∈ convexHull ℝ (Set.range Y)) := by
  intro n R Y hR hY
  rw [FixedPoints.GC4.quantity_mu_as_distance n R Y hR hY]
  have hclosed := (Set.finite_range
    (fun i : Fin 4 => WithLp.toLp 2 (Y i))).isClosed_convexHull ℝ
  have hnonempty : (convexHull ℝ
      (Set.range (fun i : Fin 4 => WithLp.toLp 2 (Y i)))).Nonempty :=
    ⟨WithLp.toLp 2 (Y 0), subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  rw [← hclosed.mem_iff_infDist_zero hnonempty]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have he : e '' convexHull ℝ (Set.range Y) =
      convexHull ℝ (Set.range (fun i : Fin 4 => WithLp.toLp 2 (Y i))) := by
    exact (e.toLinearMap.image_convexHull (Set.range Y)).trans
      (congrArg (convexHull ℝ) (Set.range_comp (WithLp.toLp 2) Y).symm)
  rw [← he]
  constructor
  · rintro ⟨x, hx, hx0⟩
    have hxzero : x = 0 := e.injective (hx0.trans e.map_zero.symm)
    simpa only [hxzero] using hx
  · intro h
    exact ⟨0, h, e.map_zero⟩

end FixedPoints.Proofs.GC4.vanishing_mu
