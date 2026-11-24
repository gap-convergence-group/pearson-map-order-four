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
import FixedPoints.Cards.FPC.rank_cardinality_continuous_family
import FixedPoints.Cards.FPC.seven_four_dimensional_sign_fixed_points
import FixedPoints.Cards.FPC.six_orthogonal_repeated_point_fixed_points
import FixedPoints.Cards.FPC.twelve_nonorthogonal_two_line_fixed_points
import FixedPoints.Cards.FPC.four_dimensional_unequal_length_rank_two
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.other_fixed_points_rank_at_most_two

lemma pearson_eq_of_fixed {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ FixedPointSet 4) (hd : ∀ i, 0 < rowLen R i) :
    pearson R = R := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hR.2
  simp only [D, mul_diagonal, diagonal_mul] at hij
  simp only [pearson, mul_diagonal, diagonal_mul, hij]
  field_simp [ne_of_gt (hd i), ne_of_gt (hd j)]

lemma scalar_scatter_equal_lengths {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hdiag : ∀ i, R i i = 1) (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : GC4.AreGramVectors R Y) (c : ℝ)
    (hc : GC4.gramScatter Y = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    EqualRowLengths R := by
  have hprod : R * H 4 * R = c • R := by
    calc
      R * H 4 * R = Y * (Yᵀ * H 4 * Y) * Yᵀ := by
        rw [hY.1]
        simp only [Matrix.mul_assoc]
      _ = c • R := by
        rw [show Yᵀ * H 4 * Y = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) from hc]
        simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hY.1]
  intro i j
  simp only [rowLen, rowLenSq, hprod, Matrix.smul_apply, smul_eq_mul, hdiag, mul_one]

lemma correlation_mem_frontier {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ CFP.CorrelationMatrices 4) :
    R ∈ frontier (CFP.CorrelationMatrices 4) := by
  apply (mem_frontier_iff_notMem_interior hR).2
  intro hi
  have hs : CFP.CorrelationMatrices 4 ⊆
      (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) ⁻¹' ({1} : Set ℝ) := by
    intro M hM
    exact hM.2 0
  have ho : IsOpenMap (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) :=
    (isOpenMap_eval 0).comp (isOpenMap_eval 0)
  have hbad := ho.interior_preimage_subset_preimage_interior (interior_mono hs hi)
  simp only [interior_singleton, Set.preimage_empty, Set.mem_empty_iff_false] at hbad

lemma coupled_root_exists : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using
    (FixedPoints.FPC.isolating_intervals_coupled_quartic
      (Polynomial.C 33 * Polynomial.X ^ 4 - Polynomial.C 28 * Polynomial.X ^ 3 +
        Polynomial.C 166 * Polynomial.X ^ 2 - Polynomial.C 28 * Polynomial.X +
        Polynomial.C 1) rfl).2

theorem solution :
    ∀ R : Matrix (Fin 4) (Fin 4) ℝ,
  (R ∈ FPC.A →
    NaturalDomain R ∧ pearson R = R ∧ R.rank = 2) ∧
  ((R ∈ FPC.Orb FPC.Q ∨ R ∈ FPC.Orb (FPC.W FPC.cStar)) →
    NaturalDomain R ∧ pearson R = R ∧ R.rank = 2 ∧
      ∀ Y : Matrix (Fin 4) (Fin 2) ℝ,
        GC4.AreGramVectors R Y →
          ∀ c : ℝ, GC4.gramScatter Y ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
  (R ∈ GC4.SignFixed →
    NaturalDomain R ∧ pearson R = R ∧ R.rank = 1 ∧
      R ∈ frontier (CFP.CorrelationMatrices 4)) := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · intro hR
    obtain ⟨hrank, hfixed, hd, _⟩ :=
      (FixedPoints.FPC.rank_cardinality_continuous_family (by norm_num)).2 R hR
    exact ⟨hfixed.1, pearson_eq_of_fixed hfixed hd, hrank⟩
  · intro hR
    have hfixed : R ∈ FixedPointSet 4 ∧ (∀ i, 0 < rowLen R i) ∧ R.rank = 2 := by
      rcases hR with hQ | hW
      · obtain ⟨hf, hd, hr, _⟩ :=
          (FixedPoints.FPC.six_orthogonal_repeated_point_fixed_points (by norm_num)).2 R hQ
        exact ⟨hf, hd, hr⟩
      · obtain ⟨hf, hr, hd, _, _⟩ :=
          (FixedPoints.FPC.twelve_nonorthogonal_two_line_fixed_points
            (by norm_num) coupled_root_exists).2 R hW
        exact ⟨hf, hd, hr⟩
    have hne : ¬ EqualRowLengths R :=
      ((FixedPoints.FPC.four_dimensional_unequal_length_rank_two
        coupled_root_exists R).2 hR).2.2.2.2.2
    refine ⟨hfixed.1.1, pearson_eq_of_fixed hfixed.1 hfixed.2.1, hfixed.2.2, ?_⟩
    intro Y hY c hc
    exact hne (scalar_scatter_equal_lengths hfixed.1.1.2.1 Y hY c hc)
  · intro hR
    obtain ⟨hrank, hfixed, hd, _⟩ :=
      (FixedPoints.FPC.seven_four_dimensional_sign_fixed_points
        (by norm_num) GC4.SignFixed rfl).2 R hR
    exact ⟨hfixed.1, pearson_eq_of_fixed hfixed hd, hrank,
      correlation_mem_frontier ⟨hfixed.1.1, hfixed.1.2.1⟩⟩

end FixedPoints.Proofs.GC4.other_fixed_points_rank_at_most_two
