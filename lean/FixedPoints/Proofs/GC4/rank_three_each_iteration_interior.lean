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
import FixedPoints.Helpers.N4.TransferNull
import FixedPoints.Helpers.N4.Rank0
import FixedPoints.Helpers.N4.RankStart
import FixedPoints.Cards.GC4.iterate_analytic_rank_three
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.rank_three_each_iteration_interior

/-- The principal `3 × 3` minor on rows and columns `{0, 1, 2}` of `corrOfVec (coordMap^[k] v)`. -/
private noncomputable def minor3 (k : ℕ) (v : Fin 6 → ℝ) : ℝ :=
  ((GC4.corrOfVec (GC4.coordMap^[k] v)).submatrix
    (Fin.castSucc : Fin 3 → Fin 4) Fin.castSucc).det

/-- For `k ≥ 1` the iterates send the coordinates of the identity matrix to those of `T`. -/
private lemma iterate_zero (k : ℕ) (hk : 1 ≤ k) :
    GC4.coordMap^[k] (0 : Fin 6 → ℝ) = FixedPoints.Helpers.N4Rank.vT := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply, FixedPoints.Helpers.N4Rank.coordMap_zero]
  exact Function.iterate_fixed FixedPoints.Helpers.N4Rank.coordMap_vT m

/-- The minor of `T = 4/3 I − 1/3 J` equals `16/27`, so it is nonzero at `v = 0`. -/
private lemma minor3_zero (k : ℕ) (hk : 1 ≤ k) : minor3 k 0 ≠ 0 := by
  unfold minor3
  rw [iterate_zero k hk, FixedPoints.Helpers.N4Rank.corr_vT, Matrix.det_fin_three]
  norm_num [FPC.T, onesMat, Matrix.one_apply, Matrix.submatrix_apply]

private lemma minor3_analytic (k : ℕ) (hk : 1 ≤ k) :
    AnalyticOnNhd ℝ (minor3 k) FixedPoints.Helpers.N4.posDefSet := by
  obtain ⟨hana, -⟩ := FixedPoints.GC4.iterate_analytic_rank_three k hk
  intro v hv
  apply FixedPoints.Helpers.N4TransferNull.determinant_analyticAt
  intro i j
  simp only [Matrix.submatrix_apply]
  exact (FixedPoints.Helpers.N4RankStart.corrOfVec_entry_analyticAt _ _ _).comp (hana v hv)

theorem solution :
    ∀ (k : ℕ), 1 ≤ k →
      MeasureTheory.volume
        {v : Fin 6 → ℝ | (GC4.corrOfVec v).PosDef ∧
          (pearson^[k] (GC4.corrOfVec v)).rank ≠ 3} = 0 := by
  intro k hk
  obtain ⟨-, hrel⟩ := FixedPoints.GC4.iterate_analytic_rank_three k hk
  refine MeasureTheory.measure_mono_null ?_
    (FixedPoints.Helpers.AnalyticNull.volume_zero_set_eq_zero
      FixedPoints.Helpers.N4Iterate.posDefSet_open
      FixedPoints.Helpers.N4Iterate.posDefSet_convex.isPreconnected
      (minor3_analytic k hk)
      ⟨0, FixedPoints.Helpers.N4Iterate.zero_mem_posDefSet, minor3_zero k hk⟩)
  rintro v ⟨hv, hrank⟩
  refine ⟨hv, ?_⟩
  by_contra hne
  obtain ⟨heq, hle⟩ := hrel v hv
  apply hrank
  apply le_antisymm hle
  rw [← heq]
  have hr := Matrix.rank_submatrix_le (GC4.corrOfVec (GC4.coordMap^[k] v))
    (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc : Fin 3 → Fin 4)
  rw [Matrix.rank_of_det_ne_zero hne] at hr
  simpa using hr

end FixedPoints.Proofs.GC4.rank_three_each_iteration_interior
