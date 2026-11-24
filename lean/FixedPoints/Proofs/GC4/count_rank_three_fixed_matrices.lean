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
import FixedPoints.Cards.FPC.complete_four_dimensional_fixed_point_classification
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
import FixedPoints.Cards.FPC.four_dimensional_rank_three_classification
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.FPC.six_antipodal_correlated_pair_fixed_points
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.count_rank_three_fixed_matrices

theorem solution :
    ∀ (p : ℕ), p = 4 →
  {R ∈ FixedPointSet p | R.rank = 3}.ncard = 6 + 4 + 1 ∧
  (6 + 4 + 1 : ℕ) = 11 := by
  intro p hp
  subst p
  have h4 : 2 ≤ (4 : ℕ) := by norm_num
  have hc : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using
      (FixedPoints.FPC.isolating_intervals_coupled_quartic
        (Polynomial.C 33 * Polynomial.X ^ 4 - Polynomial.C 28 * Polynomial.X ^ 3 +
          Polynomial.C 166 * Polynomial.X ^ 2 - Polynomial.C 28 * Polynomial.X +
          Polynomial.C 1) rfl).2
  obtain ⟨_, hdis, _, _, _, _, hT, hU, hV, _⟩ :=
    FixedPoints.FPC.complete_four_dimensional_fixed_point_classification
      h4 hc SignFixed rfl
  have htail := hdis.tail.tail.tail.tail
  have hTU : Disjoint ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ))
      (FPC.Orb FPC.U) :=
    (List.pairwise_cons.mp htail).1 _ (by simp)
  have hTV : Disjoint ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ))
      (FPC.Orb FPC.V) :=
    (List.pairwise_cons.mp htail).1 _ (by simp)
  have hUV : Disjoint (FPC.Orb FPC.U) (FPC.Orb FPC.V) :=
    List.pairwise_pair.mp htail.tail
  have hUf : (FPC.Orb FPC.U).Finite := Set.finite_of_ncard_pos (by omega)
  have hVf : (FPC.Orb FPC.V).Finite := Set.finite_of_ncard_pos (by omega)
  have hset : {R ∈ FixedPointSet 4 | R.rank = 3} =
      {FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V := by
    ext R
    constructor
    · rintro ⟨hR, hrank⟩
      exact (FixedPoints.FPC.four_dimensional_rank_three_classification R).mp
        ⟨hR.1.1, hR.1.2.1, hrank,
          FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR.1, hR.2⟩
    · intro hR
      rcases hR with (hR | hR) | hR
      · have heq : R = FPC.T := Set.mem_singleton_iff.mp hR
        subst R
        have h := FixedPoints.FPC.tetrahedral_fixed_point h4
        exact ⟨h.2.1, h.2.2.2.1⟩
      · have h := (FixedPoints.FPC.four_triangle_orthogonal_point_fixed_points h4).2 R hR
        exact ⟨h.2.1, h.1⟩
      · have h := (FixedPoints.FPC.six_antipodal_correlated_pair_fixed_points h4).2 R hR
        exact ⟨h.1, h.2.2.1⟩
  constructor
  · rw [hset, Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hTV, hUV⟩)
      ((Set.finite_singleton FPC.T).union hUf) hVf,
      Set.ncard_union_eq hTU (Set.finite_singleton FPC.T) hUf, hT, hU, hV]
  · norm_num

end FixedPoints.Proofs.GC4.count_rank_three_fixed_matrices
