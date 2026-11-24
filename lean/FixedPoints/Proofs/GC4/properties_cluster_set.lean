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
import FixedPoints.Cards.GC4.k4_compact_invariant
import FixedPoints.Cards.GC4.cluster_set_forward_invariant
import FixedPoints.Cards.GC4.rank_cluster_set
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.properties_cluster_set

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
    (GC4.clusterSet R).Nonempty ∧
    IsCompact (GC4.clusterSet R) ∧
    (∀ L ∈ GC4.clusterSet R, pearson L ∈ GC4.clusterSet R) ∧
    (∀ L ∈ GC4.clusterSet R, L.rank ≤ 3) := by
  intro R hR
  have hK : IsCompact GC4.K4 :=
    (FixedPoints.GC4.k4_compact_invariant (R 0)).1
  have htail : ∀ n : ℕ, 1 ≤ n → R n ∈ GC4.K4 := by
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [hR.2 n]
      exact FixedPoints.GC4.f_takes_values_k4 (R n) (hR.1 n)
  have hevent : ∀ᶠ n in Filter.atTop, R n ∈ GC4.K4 :=
    Filter.eventually_atTop.mpr ⟨1, htail⟩
  have hnonempty : (GC4.clusterSet R).Nonempty := by
    obtain ⟨L, _, hL⟩ := hK.exists_mapClusterPt
      (Filter.tendsto_principal.mpr hevent)
    refine ⟨L, Set.mem_iInter.mpr ?_⟩
    exact mapClusterPt_atTop_iff_forall_mem_closure.mp hL
  have hsubset : GC4.clusterSet R ⊆ GC4.K4 := by
    refine (Set.iInter_subset (fun N : ℕ => closure (R '' Set.Ici N)) 1).trans ?_
    apply closure_minimal _ hK.isClosed
    rintro _ ⟨n, hn, rfl⟩
    exact htail n hn
  have hcompact : IsCompact (GC4.clusterSet R) :=
    hK.of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure) hsubset
  refine ⟨hnonempty, hcompact, ?_, (FixedPoints.GC4.rank_cluster_set R hR).1⟩
  intro L hL
  exact (FixedPoints.GC4.cluster_set_forward_invariant R hR).1 ⟨L, hL, rfl⟩

end FixedPoints.Proofs.GC4.properties_cluster_set
