import FixedPoints.Defs
import FixedPoints.FPCDefs
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.IsStationary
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
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Coords
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Cards.CFP.rank_bound_singular_fixed_points
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.iterate_analytic_rank_three

open FixedPoints
open FixedPoints.Helpers.N4 FixedPoints.Helpers.N4Iterate

/-- The Pearson image of a legal `4 × 4` matrix has rank at most three: by the rank card its rank
is that of `M * H 4`, which is at most `4 - 1`. -/
lemma rank_pearson_le_three (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : NaturalDomain M) :
    (pearson M).rank ≤ 3 := by
  have hcard := FixedPoints.CFP.rank_bound_singular_fixed_points 4 (by norm_num) M hM
  rw [hcard.1]
  exact hcard.2.1.trans (min_le_right _ _)

/-- Every Pearson iterate of a positive definite `corrOfVec v` is legal: it is `corrOfVec` of the
corresponding iterate of `coordMap`, and legality persists along those iterates. -/
lemma pearson_iterate_legal (v : Fin 6 → ℝ) (hv : (corrOfVec v).PosDef) (j : ℕ) :
    NaturalDomain (pearson^[j] (corrOfVec v)) := by
  have h := coordMap_iterate_legal v (posDefSet_legal v hv) j
  rw [← h.2]
  exact h.1

theorem solution :
    ∀ (k : ℕ), 1 ≤ k →
  AnalyticOnNhd ℝ (GC4.coordMap^[k]) {v : Fin 6 → ℝ | (GC4.corrOfVec v).PosDef} ∧
  ∀ v : Fin 6 → ℝ, (GC4.corrOfVec v).PosDef →
    GC4.corrOfVec (GC4.coordMap^[k] v) = pearson^[k] (GC4.corrOfVec v) ∧
    (pearson^[k] (GC4.corrOfVec v)).rank ≤ 3 := by
  intro k hk
  -- Analyticity on the positive definite coordinates is `iterate_analytic`.
  refine ⟨iterate_analytic k, fun v hv => ⟨?_, ?_⟩⟩
  · -- The iterates of `coordMap` are the iterates of `pearson` on a legal start.
    exact (coordMap_iterate_legal v (posDefSet_legal v hv) k).2
  · -- For `k = j + 1` the `k`-th iterate is the Pearson image of the legal `j`-th iterate.
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_succ_apply']
    exact rank_pearson_le_three _ (pearson_iterate_legal v hv j)

end FixedPoints.Proofs.GC4.iterate_analytic_rank_three
