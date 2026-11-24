-- generated from card 01a1a024-34cf-7ed2-8552-da966889b8e7
-- statement-hash: sha256v2:a208b6cbcc6180867d873c16a708f77f05908d04837fadf7ad2f29b56b7a6dda
-- Do not edit. Change the card and regenerate.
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
import FixedPoints.GC4ExitDefs
import LeanistCards
import FixedPoints.Proofs.GC4.backward_chains_from_first_exits

open Matrix Filter Topology

namespace FixedPoints.GC4

theorem backward_chains_from_first_exits :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
        (K : Set (Matrix (Fin 4) (Fin 4) ℝ)),
      GC4.IsLegalOrbit R →
      (¬ ∃ X : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds X)) →
      (K = FPC.A ∨
        ∃ S ∈ GC4.isolatedFixedPoints, K = {S}) →
      (∃ X ∈ GC4.clusterSet R, X ∈ K) →
      ∃ V₀ : Set (Matrix (Fin 4) (Fin 4) ℝ),
        IsOpen V₀ ∧ K ⊆ V₀ ∧
        ∀ V : Set (Matrix (Fin 4) (Fin 4) ℝ),
          IsOpen V → K ⊆ V → V ⊆ V₀ →
          ∃ U₀ : Set (Matrix (Fin 4) (Fin 4) ℝ),
            IsOpen U₀ ∧ K ⊆ U₀ ∧ closure U₀ ⊆ V ∧
            ∀ U : Set (Matrix (Fin 4) (Fin 4) ℝ),
              IsOpen U → K ⊆ U → U ⊆ U₀ →
              U ⊆ V → closure U ⊆ V →
              ∃ L : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
                (∀ m : ℕ, L m ∈ GC4.clusterSet R) ∧
                (∀ m : ℕ, 1 ≤ m → pearson (L m) = L (m - 1)) ∧
                (∀ m : ℕ, 1 ≤ m → L m ∈ closure U) ∧
                L 0 ∈ V \ U ∧
                pearson (L 0) ≠ L 0 ∧
                GC4.IsFirstExitPoint R K U (L 0) := by exact_reverting @Proofs.GC4.backward_chains_from_first_exits.solution

end FixedPoints.GC4
