-- generated from card 01a1c8f3-3961-7d85-aa60-e14e1b14ee02
-- statement-hash: sha256v2:04e3c37ac9cf61c6bf7439a0ee86905105113088f636f3689db157a2dbdd79d2
-- Do not edit. Change the card and regenerate.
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
import LeanistCards
import FixedPoints.Proofs.GC4.rank_three_fixed_points_by_kernel

open Matrix

namespace FixedPoints.GC4

theorem rank_three_fixed_points_by_kernel :
    ∀ R : Matrix (Fin 4) (Fin 4) ℝ,
      (NaturalDomain R → pearson R = R → R.rank = 3 →
        ∀ w : Fin 4 → ℝ,
          LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} →
            (GC4.HasPositiveSupport w 2 → R ∈ FPC.Orb FPC.V) ∧
            (GC4.HasPositiveSupport w 3 → R ∈ FPC.Orb FPC.U) ∧
            ((∀ i, 0 < w i) → R = FPC.T) ∧
            ¬ GC4.IsMixedSign w) ∧
      ((NaturalDomain R ∧ pearson R = R ∧ R.rank = 3) ↔
        R ∈ FPC.Orb FPC.V ∨ R ∈ FPC.Orb FPC.U ∨ R ∈ FPC.Orb FPC.T) := by exact_reverting @Proofs.GC4.rank_three_fixed_points_by_kernel.solution

end FixedPoints.GC4
