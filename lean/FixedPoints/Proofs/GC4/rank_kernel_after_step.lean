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
import FixedPoints.Cards.GC4.rank_transition
import FixedPoints.Cards.GC4.kernel_transport
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.rank_kernel_after_step

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
  NaturalDomain R →
  R.rank = 3 →
  LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} →
  ones 4 ⬝ᵥ w ≠ 0 →
  (pearson R).rank = 3 ∧
    LinearMap.ker (pearson R).mulVecLin = Submodule.span ℝ {D R *ᵥ w} := by
  classical
  intro R w hR hrank hker hones
  have hRw : R *ᵥ w = 0 := by
    change R.mulVecLin w = 0
    apply LinearMap.mem_ker.mp
    rw [hker]
    exact Submodule.mem_span_singleton_self w
  have hsymm : Rᵀ = R := hR.1.isHermitian.isSymm
  have hnot : ones 4 ∉ range R := by
    rintro ⟨v, hv⟩
    change R *ᵥ v = ones 4 at hv
    apply hones
    calc
      ones 4 ⬝ᵥ w = w ⬝ᵥ (R *ᵥ v) := by rw [hv, dotProduct_comm]
      _ = v ⬝ᵥ (R *ᵥ w) := by
        simpa only [hsymm] using Matrix.dotProduct_transpose_mulVec R w v
      _ = 0 := by rw [hRw, dotProduct_zero]
  constructor
  · have ht := FixedPoints.GC4.rank_transition R hR
    rw [if_neg hnot, hrank, sub_zero] at ht
    exact_mod_cast ht
  · exact FixedPoints.GC4.kernel_transport R w hR hrank hker hones

end FixedPoints.Proofs.GC4.rank_kernel_after_step
