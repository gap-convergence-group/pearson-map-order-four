-- generated from card 01a1c8f3-3957-7f31-b17b-22a16cd75ee8
-- statement-hash: sha256v2:648e08fedc5861983e98f2d0247012e896214359f02b167e43033ad5252a8785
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
import FixedPoints.Proofs.GC4.sign_trap_exists

namespace FixedPoints.GC4

theorem sign_trap_exists :
    ∀ (S : Matrix (Fin 4) (Fin 4) ℝ) (hS : S ∈ GC4.SignFixed),
      ∃ N : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen N ∧ GC4.IsSignTrap S N := by exact_reverting @Proofs.GC4.sign_trap_exists.solution

end FixedPoints.GC4
