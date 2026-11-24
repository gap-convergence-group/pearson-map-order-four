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
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
import FixedPoints.Cards.GC4.boundary_null
import FixedPoints.Cards.GC4.rank_three_each_iteration_interior

/-!
# Almost every orbit has rank three after the first step (the manuscript's route)

The exceptional starting points split into the boundary of the legal domain, a null set by
`GC4.boundary_null`, and, for some `k ≥ 1`, the positive definite starts whose `k`th iterate does
not have rank three, a null set for each `k` by `GC4.rank_three_each_iteration_interior`. A legal
orbit from `corrOfVec v` is the Pearson orbit `k ↦ pearson^[k] (corrOfVec v)`, and that orbit is
legal by forward invariance of the natural domain.
-/

namespace FixedPoints.Proofs.GC4.almost_every_orbit_rank_three

theorem solution :
    ∀ (_ : Unit),
  MeasureTheory.volume
    {v : Fin 6 → ℝ |
      NaturalDomain (GC4.corrOfVec v) ∧
      ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
        GC4.IsLegalOrbit R → R 0 = GC4.corrOfVec v →
        ¬ (∀ k : ℕ, 1 ≤ k → (R k).rank = 3)} = 0 := by
  classical
  intro _
  -- The Pearson orbit of a legal start stays in the natural domain.
  have hiter : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), NaturalDomain R →
      ∀ k : ℕ, NaturalDomain (pearson^[k] R) := by
    intro R hR k
    induction k with
    | zero => exact hR
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (CFP.forward_invariance_natural_domain 4 (by norm_num)).1 _ ih
  -- Boundary set and the countable union of the interior rank-drop sets.
  have hB := GC4.boundary_null ()
  have hU : MeasureTheory.volume (⋃ k : ℕ,
      {v : Fin 6 → ℝ | (GC4.corrOfVec v).PosDef ∧
        (pearson^[k + 1] (GC4.corrOfVec v)).rank ≠ 3}) = 0 :=
    MeasureTheory.measure_iUnion_null fun k =>
      GC4.rank_three_each_iteration_interior (k + 1) (by omega)
  refine MeasureTheory.measure_mono_null ?_
    (MeasureTheory.measure_union_null hB hU)
  intro v hv
  obtain ⟨hnd, hbad⟩ := hv
  by_cases hpd : (GC4.corrOfVec v).PosDef
  · right
    have hlegal : GC4.IsLegalOrbit
        (fun k : ℕ => pearson^[k] (GC4.corrOfVec v)) :=
      ⟨fun k => hiter _ hnd k, fun k => Function.iterate_succ_apply' _ _ _⟩
    have h := hbad _ hlegal rfl
    simp only [not_forall, exists_prop] at h
    obtain ⟨k, hk, hrank⟩ := h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Set.mem_iUnion.2 ⟨j, hpd, hrank⟩
  · left
    exact ⟨⟨hnd.1, hnd.2.1⟩, hpd⟩

end FixedPoints.Proofs.GC4.almost_every_orbit_rank_three
