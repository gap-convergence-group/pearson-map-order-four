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
import FixedPoints.Cards.GC4.global_convergence_order_four
import FixedPoints.Cards.GC4.support_three_limit_not_q_or_t
import FixedPoints.Cards.FPC.four_dimensional_rank_three_classification
import FixedPoints.Cards.CFP.rank_bound_singular_fixed_points
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Helpers.N4.Assemble
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
import FixedPoints.Cards.FPC.six_antipodal_correlated_pair_fixed_points
import FixedPoints.Cards.GC4.volume_monotonicity
import FixedPoints.Cards.GC4.rank_cluster_set
import FixedPoints.Cards.FPC.complete_classification_dimensions_two_through_four
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.limits_positive_support_three

theorem solution_weak :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  ¬ GC4.IsStationary R →
  (∀ k : ℕ, (R k).rank = 3 ∧
    ∃ w : Fin 4 → ℝ,
      LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
      GC4.HasPositiveSupport w 3) →
  ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
    Filter.Tendsto R Filter.atTop (nhds L) ∧
      ((L.rank ≤ 2 ∧ L ∈ FixedPointSet 4) ∨ L ∈ FPC.Orb FPC.V) := by
  intro R hR hnonstat hsupport
  obtain ⟨S, L, hS0, hS, hL, hfixed, hlim⟩ :=
    FixedPoints.GC4.global_convergence_order_four (R 0) (hR.1 0)
  have heq : S = R := by
    funext k
    induction k with
    | zero => exact hS0
    | succ k ih => rw [hS.2 k, hR.2 k, ih]
  rw [heq] at hlim
  have hmem : L ∈ FixedPointSet 4 :=
    FixedPoints.Helpers.N4Assemble.mem_fixedPointSet_of_pearson_eq L hL hfixed
  refine ⟨L, hlim, ?_⟩
  by_cases hlow : L.rank ≤ 2
  · exact Or.inl ⟨hlow, hmem⟩
  · have hb := FixedPoints.CFP.rank_bound_singular_fixed_points 4 (by norm_num) L hL
    have hrank : L.rank = 3 := by
      rw [hfixed] at hb
      have hle := hb.1.trans_le (hb.2.1.trans (min_le_right _ _))
      omega
    have hclass :=
      (FixedPoints.FPC.four_dimensional_rank_three_classification L).mp
        ⟨hL.1, hL.2.1, hrank,
          FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) L hL, hmem.2⟩
    have hexcluded :=
      FixedPoints.GC4.support_three_limit_not_q_or_t R hR hnonstat hsupport
    rcases hclass with (hT | hU) | hV
    · have hLT : L = FPC.T := hT
      exact False.elim (hexcluded.2 (hLT ▸ hlim))
    · exact False.elim (hexcluded.1 L hU hlim)
    · exact Or.inr hV

/-! ### The statement of the revision of 2026-11-12 (151a4ae)

`solution_weak` above is the statement this card had before that revision; `solution` below is the statement it has now. -/

lemma supportThreeVolume_orb_V (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L ∈ FPC.Orb FPC.V) : GC4.supportThreeVolume L = 0 := by
  classical
  obtain ⟨π, rfl⟩ := hL
  let u : Fin 4 → ℝ := Pi.single (π.symm 0) 1 + Pi.single (π.symm 1) 1
  have hpq : π.symm 0 ≠ π.symm 1 := π.symm.injective.ne (by decide)
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrFun h (π.symm 0)
    simp [u, hpq] at h0
  have hker : (FPC.V.submatrix π π).mulVec u = 0 := by
    dsimp [u]
    rw [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    ext j
    change FPC.V (π j) (π (π.symm 0)) + FPC.V (π j) (π (π.symm 1)) = 0
    simp only [Equiv.apply_symm_apply]
    generalize π j = a
    fin_cases a <;> norm_num [FPC.V]
  have havoid : ∀ p q : Fin 4, ∃ i : Fin 3,
      i.castSucc ≠ p ∧ i.castSucc ≠ q := by decide
  obtain ⟨i, hip, hiq⟩ := havoid (π.symm 0) (π.symm 1)
  have hi : u i.castSucc = 0 := by
    simp [u, hip, hiq]
  exact FixedPoints.Proofs.GC4.capture_at_q.V_zero_of_minor _ i
    (FixedPoints.Proofs.GC4.capture_at_q.minor_zero _ u hu hker _ hi)

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      ¬ GC4.IsStationary R →
      (∀ k, (R k).rank = 3) →
      (∀ k, ∃ w : Fin 4 → ℝ,
        LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
        GC4.HasPositiveSupport w 3 ∧ w 3 = 0) →
      Filter.Tendsto (fun k => GC4.supportThreeVolume (R k)) Filter.atTop (nhds 0) ∧
      ∃ L ∈ FixedPointSet 4, Filter.Tendsto R Filter.atTop (nhds L) ∧
        (L.rank ≤ 2 ∨ (L.rank = 3 ∧ L ∈ FPC.Orb FPC.V)) := by
  intro R hR hnonstat hrank hsupport
  have hweak : ∀ k : ℕ, (R k).rank = 3 ∧
      ∃ w : Fin 4 → ℝ,
        LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
        GC4.HasPositiveSupport w 3 := by
    intro k
    obtain ⟨w, hw, hpos, _⟩ := hsupport k
    exact ⟨hrank k, w, hw, hpos⟩
  obtain ⟨L, hlim, hclass⟩ := solution_weak R hR hnonstat hweak
  have hfixed : L ∈ FixedPointSet 4 :=
    FixedPoints.Proofs.GC4.convergence_rank_at_most_two.limit_fixed R hR L hlim
  have hvol : GC4.supportThreeVolume L = 0 := by
    rcases hclass with hlow | hV
    · exact FixedPoints.Proofs.GC4.capture_at_q.V_rank_le_two L hlow.1
    · exact supportThreeVolume_orb_V L hV
  refine ⟨?_, L, hfixed, hlim, ?_⟩
  · have hvlim :=
      (FixedPoints.Proofs.GC4.capture_at_q.V_cont.tendsto L).comp hlim
    rw [hvol] at hvlim
    exact hvlim
  · rcases hclass with hlow | hV
    · exact Or.inl hlow.1
    · have htype :=
        (FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).2 L hV
      exact Or.inr ⟨htype.2.2.1, hV⟩

end FixedPoints.Proofs.GC4.limits_positive_support_three
