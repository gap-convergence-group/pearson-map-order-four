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
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.rank_cluster_set

lemma rank_lowerSemicontinuous :
    LowerSemicontinuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.rank) := by
  let T : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  have hT : Continuous T := T.continuous_of_finiteDimensional
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro n
  have h := (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := Fin 4 → ℝ)
    (F := Fin 4 → ℝ) (n + 1)).preimage hT
  convert h using 1
  ext M
  change n < M.rank ↔ (↑(n + 1) : Cardinal) ≤ M.mulVecLin.rank
  rw [LinearMap.rank, ← Module.finrank_eq_rank]
  exact_mod_cast (Nat.succ_le_iff.symm : n < M.rank ↔ n + 1 ≤ M.rank)

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
    (∀ L ∈ GC4.clusterSet R, L.rank ≤ 3) ∧
    (∀ k : ℕ, 1 ≤ k → (R k).rank ≤ 3) ∧
    LowerSemicontinuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.rank) ∧
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.rank = 3 →
      ∃ U : Set (Matrix (Fin 4) (Fin 4) ℝ),
        IsOpen U ∧ M ∈ U ∧
          ∀ L ∈ GC4.clusterSet R, L ∈ U → L.rank = 3) := by
  intro R hR
  have horbit : ∀ k : ℕ, 1 ≤ k → (R k).rank ≤ 3 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨heq, hle, _⟩ :=
      FixedPoints.CFP.rank_bound_singular_fixed_points 4 (by norm_num) (R j) (hR.1 j)
    rw [hR.2 j, heq]
    exact hle.trans (min_le_right _ _)
  have hsemi := rank_lowerSemicontinuous
  have hcluster : ∀ L ∈ GC4.clusterSet R, L.rank ≤ 3 := by
    intro L hL
    have hclosed : IsClosed {M : Matrix (Fin 4) (Fin 4) ℝ | M.rank ≤ 3} :=
      hsemi.isClosed_preimage 3
    have hsubset : R '' Set.Ici 1 ⊆ {M : Matrix (Fin 4) (Fin 4) ℝ | M.rank ≤ 3} := by
      rintro _ ⟨k, hk, rfl⟩
      exact horbit k hk
    exact (hclosed.closure_subset_iff.mpr hsubset) ((Set.mem_iInter.mp hL) 1)
  refine ⟨hcluster, horbit, hsemi, ?_⟩
  intro M hM
  refine ⟨{L : Matrix (Fin 4) (Fin 4) ℝ | 2 < L.rank},
    hsemi.isOpen_preimage 2, ?_, ?_⟩
  · change 2 < M.rank
    omega
  · intro L hL hU
    have hle := hcluster L hL
    change 2 < L.rank at hU
    omega

end FixedPoints.Proofs.GC4.rank_cluster_set
