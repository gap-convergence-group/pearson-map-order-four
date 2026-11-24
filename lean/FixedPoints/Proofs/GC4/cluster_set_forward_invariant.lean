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
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.cluster_set_forward_invariant

lemma k4_closed : IsClosed K4 := by
  unfold K4 CFP.CorrelationMatrices
  simp only [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
  refine (Matrix.posSemidef_is_closed.inter (isClosed_iInter fun i => ?_)).inter ?_
  · exact isClosed_eq (continuous_id.matrix_elem i i) continuous_const
  · refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
    exact isClosed_const.inter (isClosed_le (continuous_id.matrix_elem i j) continuous_const)

lemma k4_legal {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : L ∈ K4) : NaturalDomain L := by
  refine ⟨hL.1.1, hL.1.2, ?_⟩
  intro h
  obtain ⟨i, j, _, hij⟩ := hL.2
  rw [h] at hij
  norm_num [onesMat] at hij

lemma pearson_cont_at {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : L ∈ K4) :
    ContinuousAt (@pearson 4) L := by
  have hq : Continuous (fun R : Matrix (Fin 4) (Fin 4) ℝ => R * H 4 * R) :=
    (continuous_id.mul continuous_const).mul continuous_id
  have hd : ∀ i, ContinuousAt (fun R : Matrix (Fin 4) (Fin 4) ℝ => rowLen R i) L := by
    intro i
    exact (hq.matrix_elem i i).continuousAt.sqrt
  have hn : ∀ i, rowLen L i ≠ 0 := fun i =>
    ne_of_gt (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) L (k4_legal hL) i)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal]
  apply ContinuousAt.mul
  · apply ContinuousAt.mul
    · exact (hd i).inv₀ (hn i)
    · exact (hq.matrix_elem i j).continuousAt
  · exact (hd j).inv₀ (hn j)

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
    (pearson '' GC4.clusterSet R ⊆ GC4.clusterSet R) ∧
    ContinuousOn (@pearson 4) GC4.K4 ∧
    (∀ (k : ℕ → ℕ) (L : Matrix (Fin 4) (Fin 4) ℝ),
      StrictMono k →
      Tendsto (fun j => R (k j)) atTop (nhds L) →
      Tendsto (fun j => R (k j + 1)) atTop (nhds (pearson L))) := by
  intro R hR
  have htail : ∀ n, 1 ≤ n → R n ∈ K4 := by
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [hR.2 n]
      exact FixedPoints.GC4.f_takes_values_k4 (R n) (hR.1 n)
  have hc : clusterSet R ⊆ K4 := by
    intro L hL
    apply closure_minimal (s := R '' Set.Ici 1) ?_ k4_closed
      (Set.mem_iInter.mp hL 1)
    rintro _ ⟨n, hn, rfl⟩
    exact htail n hn
  constructor
  · rintro _ ⟨L, hL, rfl⟩
    apply Set.mem_iInter.mpr
    intro N
    apply closure_mono (s := pearson '' (R '' Set.Ici N)) ?_
      (mem_closure_image (pearson_cont_at (hc hL)) (Set.mem_iInter.mp hL N))
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n + 1, le_trans hn (Nat.le_succ n), hR.2 n⟩
  · refine ⟨fun L hL => (pearson_cont_at hL).continuousWithinAt, ?_⟩
    intro k L hk hlim
    have hLK : L ∈ K4 := k4_closed.mem_of_tendsto hlim
      ((hk.tendsto_atTop.eventually (eventually_ge_atTop 1)).mono fun j hj => htail (k j) hj)
    have hnext := (pearson_cont_at hLK).tendsto.comp hlim
    simpa only [Function.comp_def, ← hR.2] using hnext

end FixedPoints.Proofs.GC4.cluster_set_forward_invariant
