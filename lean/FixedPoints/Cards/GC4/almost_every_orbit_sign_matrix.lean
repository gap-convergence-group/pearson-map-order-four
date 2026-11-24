-- generated from card 01a1c6cd-991b-734e-94ee-ffc301a1d645
-- statement-hash: sha256v2:ce8b38e092c0696461f776a402097e5a1025a71f10219569ab18efe8a7bd149c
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
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.GC4Coords
import LeanistCards
import FixedPoints.Proofs.GC4.almost_every_orbit_sign_matrix

open Topology

namespace FixedPoints.GC4

theorem almost_every_orbit_sign_matrix :
    ∀ (_ : Unit),
      (0 < MeasureTheory.volume
        {v : Fin 6 → ℝ | NaturalDomain (GC4.corrOfVec v)}) ∧
      MeasureTheory.volume
        {v : Fin 6 → ℝ |
          NaturalDomain (GC4.corrOfVec v) ∧
          ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
            GC4.IsLegalOrbit R → R 0 = GC4.corrOfVec v →
            ¬ (∃ S : Matrix (Fin 4) (Fin 4) ℝ,
              S ∈ GC4.SignFixed ∧ Filter.Tendsto R Filter.atTop (nhds S))} = 0 := by exact_reverting @Proofs.GC4.almost_every_orbit_sign_matrix.solution

end FixedPoints.GC4
