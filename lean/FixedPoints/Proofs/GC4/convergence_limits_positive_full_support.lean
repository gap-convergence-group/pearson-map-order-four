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
import FixedPoints.Cards.GC4.global_convergence_order_four
import FixedPoints.Cards.GC4.positive_kernel_limit_t_stationary
import FixedPoints.Cards.CFP.rank_bound_singular_fixed_points
import FixedPoints.Cards.FPC.four_dimensional_rank_three_classification
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Helpers.N4.Assemble
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
open Matrix Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.convergence_limits_positive_full_support

theorem solution_weak :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k, (R k).rank = 3 ∧
    ∃ w : Fin 4 → ℝ,
      LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
      ∀ i, 0 < w i) →
  (∃ L : Matrix (Fin 4) (Fin 4) ℝ,
    Filter.Tendsto R Filter.atTop (nhds L)) ∧
  (¬ (GC4.IsStationary R ∧ R 0 = FPC.T) →
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      Filter.Tendsto R Filter.atTop (nhds L) ∧
      ((L ∈ FixedPointSet 4 ∧ L.rank ≤ 2) ∨
        L ∈ FPC.Orb FPC.V ∨ L ∈ FPC.Orb FPC.U)) := by
  intro R hR hpositive
  obtain ⟨S, L, hS0, hS, hL, hfix, hlim⟩ :=
    FixedPoints.GC4.global_convergence_order_four (R 0) (hR.1 0)
  have hSR : S = R := by
    funext k
    induction k with
    | zero => exact hS0
    | succ k ih =>
      rw [hS.2 k, hR.2 k, ih]
  subst S
  refine ⟨⟨L, hlim⟩, ?_⟩
  intro hnonstationary
  refine ⟨L, hlim, ?_⟩
  have hfixed : L ∈ FixedPointSet 4 :=
    FixedPoints.Helpers.N4Assemble.mem_fixedPointSet_of_pearson_eq L hL hfix
  by_cases hrank : L.rank ≤ 2
  · exact Or.inl ⟨hfixed, hrank⟩
  · have hbounds :=
      FixedPoints.CFP.rank_bound_singular_fixed_points 4 (by norm_num) L hL
    have hle : L.rank ≤ 3 := by
      have heq := hbounds.1
      have hbound := hbounds.2.1
      rw [hfix] at heq
      omega
    have hrank3 : L.rank = 3 := by omega
    have hclass :=
      (FixedPoints.FPC.four_dimensional_rank_three_classification L).mp
        ⟨hL.1, hL.2.1, hrank3,
          FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) L hL,
          hfixed.2⟩
    rcases hclass with (hT | hU) | hV
    · have hLT : L = FPC.T := hT
      have hsupport : ∀ k : ℕ, (R k).rank = 3 ∧
          ∃ w : Fin 4 → ℝ,
            LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
            GC4.HasPositiveSupport w 4 := by
        intro k
        obtain ⟨hk, w, hker, hw⟩ := hpositive k
        refine ⟨hk, w, hker, (fun i => (hw i).le), ?_⟩
        have hset : {i : Fin 4 | 0 < w i} = Set.univ := by
          ext i
          simp [hw i]
        rw [hset]
        simp
      have hconstant := FixedPoints.Proofs.GC4.positive_kernel_limit_t_stationary.solution_weak
        R hR hsupport (hLT ▸ hlim)
      exact (hnonstationary ⟨fun k => (hconstant (k + 1)).trans (hconstant k).symm,
        hconstant 0⟩).elim
    · exact Or.inr (Or.inr hU)
    · exact Or.inr (Or.inl hV)

/-! ### The statement of the revision of 2026-11-12 (151a4ae)

`solution_weak` above is the statement this card had before that revision; `solution` below is the statement it has now. -/

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      (∀ k, (R k).rank = 3 ∧
        ∃ w : Fin 4 → ℝ,
          LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
          ∀ i, 0 < w i) →
      (∃ L ∈ FixedPointSet 4, Filter.Tendsto R Filter.atTop (nhds L)) ∧
      (¬ (GC4.IsStationary R ∧ R 0 = FPC.T) →
        ∃ L ∈ FixedPointSet 4,
          Filter.Tendsto R Filter.atTop (nhds L) ∧
          (L.rank ≤ 2 ∨ L ∈ FPC.Orb FPC.V ∨ L ∈ FPC.Orb FPC.U)) := by
  intro R hR hpositive
  obtain ⟨hconverges, hclassified⟩ := solution_weak R hR hpositive
  constructor
  · obtain ⟨L, hlim⟩ := hconverges
    exact ⟨L,
      FixedPoints.Proofs.GC4.convergence_rank_at_most_two.limit_fixed R hR L hlim,
      hlim⟩
  · intro hnonstationary
    obtain ⟨L, hlim, hclass⟩ := hclassified hnonstationary
    refine ⟨L,
      FixedPoints.Proofs.GC4.convergence_rank_at_most_two.limit_fixed R hR L hlim,
      hlim, ?_⟩
    rcases hclass with hlow | hV | hU
    · exact Or.inl hlow.2
    · exact Or.inr (Or.inl hV)
    · exact Or.inr (Or.inr hU)

end FixedPoints.Proofs.GC4.convergence_limits_positive_full_support
