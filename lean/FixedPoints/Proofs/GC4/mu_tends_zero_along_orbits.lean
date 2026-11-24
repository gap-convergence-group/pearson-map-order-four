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
import FixedPoints.Cards.GC4.convex_hull_contraction
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.mu_tends_zero_along_orbits

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
    Tendsto (fun k => GC4.mu (R k)) atTop (𝓝 (0 : ℝ)) := by
  intro R hR
  have hnonneg : ∀ k, 0 ≤ GC4.mu (R k) := fun k => Real.sqrt_nonneg _
  have hq0 : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have hq1 : Real.sqrt 3 / 2 < 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3 : ℝ)]
  have hstep : ∀ k, GC4.mu (R (k + 1)) ≤ (Real.sqrt 3 / 2) * GC4.mu (R k) := by
    intro k
    rw [hR.2 k]
    exact (FixedPoints.GC4.convex_hull_contraction (R k) (hR.1 k)).trans
      (mul_le_mul_of_nonneg_left
        (div_le_self (hnonneg k) (by linarith [hnonneg k])) hq0)
  have hbound : ∀ k, GC4.mu (R k) ≤ (Real.sqrt 3 / 2) ^ k * GC4.mu (R 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        GC4.mu (R (k + 1)) ≤ (Real.sqrt 3 / 2) * GC4.mu (R k) := hstep k
        _ ≤ (Real.sqrt 3 / 2) * ((Real.sqrt 3 / 2) ^ k * GC4.mu (R 0)) :=
          mul_le_mul_of_nonneg_left ih hq0
        _ = (Real.sqrt 3 / 2) ^ (k + 1) * GC4.mu (R 0) := by ring
  apply squeeze_zero hnonneg hbound
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (GC4.mu (R 0))

end FixedPoints.Proofs.GC4.mu_tends_zero_along_orbits
