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
import FixedPoints.Cards.CFP.rank_bound_singular_fixed_points
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
import FixedPoints.Cards.GC4.properties_cluster_set
import FixedPoints.Cards.GC4.capture_lower_rank_cluster_points
import FixedPoints.Cards.GC4.mixed_sign_orbits_move_toward_zero_coordinate
import FixedPoints.Cards.GC4.boundary_capture
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.mixed_sign_convergence

theorem solution :
    ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
  GC4.IsLegalOrbit R →
  GC4.HasMixedSignKernel (R 0) →
  ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (𝓝 L) := by
  classical
  intro R hR hmixed
  have hrank : Antitone (fun k => (R k).rank) := by
    apply antitone_nat_of_succ_le
    intro k
    obtain ⟨heq, hle, _⟩ :=
      FixedPoints.CFP.rank_bound_singular_fixed_points 4 (by norm_num) (R k) (hR.1 k)
    rw [hR.2 k, heq]
    exact hle.trans (min_le_left _ _)
  by_cases hthree : ∀ k, (R k).rank = 3
  · obtain ⟨L, hL⟩ := (FixedPoints.GC4.properties_cluster_set R hR).1
    have hle := (FixedPoints.GC4.properties_cluster_set R hR).2.2.2 L hL
    by_cases hlow : L.rank ≤ 2
    · exact FixedPoints.GC4.capture_lower_rank_cluster_points R hR
        (Or.inl ⟨L, hL, hlow⟩)
    · have heq : L.rank = 3 := by omega
      obtain ⟨w, hw, hnonneg, hker, hzero⟩ :=
        (FixedPoints.Proofs.GC4.mixed_sign_orbits_move_toward_zero_coordinate.solution_weak R hR).2
          hthree hmixed L hL
      apply FixedPoints.GC4.boundary_capture R hR
      exact ⟨L, hL, heq, w, {i | 0 < w i}.ncard, hw, hker,
        ⟨hnonneg, rfl⟩, hzero⟩
  · push Not at hthree
    obtain ⟨n, hn⟩ := hthree
    have hnle : (R n).rank ≤ 2 := by
      have hle : (R n).rank ≤ (R 0).rank := hrank (Nat.zero_le n)
      have hzero : (R 0).rank = 3 := hmixed.2.1
      omega
    have htail : GC4.IsLegalOrbit (fun k => R (k + n)) := by
      constructor
      · intro k
        exact hR.1 (k + n)
      · intro k
        simpa only [Nat.add_right_comm k 1 n] using hR.2 (k + n)
    obtain ⟨L, _, hlim⟩ := FixedPoints.Proofs.GC4.convergence_rank_at_most_two.solution_weak
      (fun k => R (k + n)) htail
      (fun k => (hrank (Nat.le_add_left n k)).trans hnle)
    exact ⟨L, (tendsto_add_atTop_iff_nat n).1 hlim⟩

end FixedPoints.Proofs.GC4.mixed_sign_convergence
