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
import FixedPoints.Cards.GC4.gram_representation_correlation_matrix
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.kernel_support_two_gives_antipodal_pair

theorem solution :
    ∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin n) ℝ) (w : Fin 4 → ℝ),
  R ∈ CFP.CorrelationMatrices 4 →
  R.rank = 3 →
  GC4.AreGramVectors R Y →
  LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} →
  0 < w 0 → 0 < w 1 → w 2 = 0 → w 3 = 0 →
  R *ᵥ w = 0 →
  Y 0 = -Y 1 := by
  intro n R Y w hR _hRank hY _hKer hw0 hw1 hw2 hw3 hRw
  have hgram :=
    (FixedPoints.GC4.gram_representation_correlation_matrix n R Y hR hY).1
  have hsym : R 1 0 = R 0 1 := by
    rw [hgram 1 0, hgram 0 1, dotProduct_comm]
  have h0 := congrFun hRw (0 : Fin 4)
  have h1 := congrFun hRw (1 : Fin 4)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hw2, hw3, hR.2] at h0 h1
  rw [hsym] at h1
  have hprod : (w 0 + w 1) * (1 + R 0 1) = 0 := by
    nlinarith [h0, h1]
  have h01 : R 0 1 = -1 := by
    have hz := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (add_pos hw0 hw1))
    linarith
  have hsum : (Y 0 + Y 1) ⬝ᵥ (Y 0 + Y 1) = 0 := by
    simp only [add_dotProduct, dotProduct_add, ← hgram]
    rw [hR.2 0, hR.2 1, hsym, h01]
    norm_num
  exact add_eq_zero_iff_eq_neg.mp (dotProduct_self_eq_zero.mp hsum)

end FixedPoints.Proofs.GC4.kernel_support_two_gives_antipodal_pair
