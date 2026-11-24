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
import FixedPoints.Cards.GC4.f_takes_values_k4
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.k4_compact_invariant

open Matrix

lemma correlation_entry_bounds (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R ∈ CFP.CorrelationMatrices 4) (i j : Fin 4) :
    -1 ≤ R i j ∧ R i j ≤ 1 := by
  have hs : R j i = R i j := by simpa using hR.1.isHermitian.apply i j
  have hp := hR.1.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hm := hR.1.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, hR.2, hs] at hp hm
  constructor <;> linarith

lemma k4_isCompact : IsCompact GC4.K4 := by
  have hdiag : IsClosed {R : Matrix (Fin 4) (Fin 4) ℝ | ∀ i, R i i = 1} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have hcorr : IsClosed (CFP.CorrelationMatrices 4) := by
    exact Matrix.posSemidef_is_closed.inter hdiag
  have hentry : IsClosed {R : Matrix (Fin 4) (Fin 4) ℝ |
      ∃ i j : Fin 4, i < j ∧ R i j ≤ 3 / 4} := by
    simp only [Set.setOf_exists]
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hij : i < j
    · simpa only [hij, true_and] using
        (isClosed_le (show Continuous (fun R : Matrix (Fin 4) (Fin 4) ℝ => R i j)
          by fun_prop) continuous_const (g := fun _ => (3 / 4 : ℝ)))
    · simp [hij]
  have hclosed : IsClosed GC4.K4 := hcorr.inter hentry
  have hbox : IsCompact {R : Matrix (Fin 4) (Fin 4) ℝ |
      ∀ i j, R i j ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  exact hbox.of_isClosed_subset hclosed fun R hR i j =>
    correlation_entry_bounds R hR.1 i j

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ),
  IsCompact GC4.K4 ∧ (R ∈ GC4.K4 → pearson R ∈ GC4.K4) := by
  intro R
  refine ⟨k4_isCompact, ?_⟩
  intro hR
  apply FixedPoints.GC4.f_takes_values_k4 R
  refine ⟨hR.1.1, hR.1.2, ?_⟩
  intro hones
  obtain ⟨i, j, _, hij⟩ := hR.2
  norm_num [hones, onesMat] at hij

end FixedPoints.Proofs.GC4.k4_compact_invariant
