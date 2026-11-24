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
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.finite_sets_cluster_points

lemma finite_fixed_convergence {X : Type*} [MetricSpace X]
    (u : ℕ → X) (g : X → X) (K S : Set X)
    (hK : IsCompact K) (hu : ∀ n, u n ∈ K)
    (hS : S.Finite)
    (hcluster : ∀ x, MapClusterPt x atTop u → x ∈ S)
    (hg : ∀ x ∈ S, ContinuousAt g x ∧ g x = x)
    (hstep : ∀ n, u (n + 1) = g (u n)) :
    ∃ L ∈ S, Tendsto u atTop (𝓝 L) := by
  obtain ⟨L, _, hL⟩ := hK.exists_mapClusterPt (f := atTop) (u := u)
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hu))
  have hLS := hcluster L hL
  have hnhds : (S \ {L})ᶜ ∈ 𝓝 L :=
    (hS.sdiff (t := {L})).isClosed.compl_mem_nhds (by simp)
  obtain ⟨ε, hε, hsep⟩ := Metric.mem_nhds_iff.mp hnhds
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hisolate : ∀ x ∈ S, x ∈ Metric.closedBall L r → x = L := by
    intro x hx hdist
    have hball : x ∈ Metric.ball L ε := by
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hdist) (by dsimp [r]; linarith)
    have hxnot := hsep hball
    by_contra hne
    exact hxnot ⟨hx, hne⟩
  let f : Filter ℕ := atTop ⊓ 𝓟 {n | u n ∈ Metric.closedBall L r}
  have hinside : ∀ᶠ n in f, u n ∈ Metric.closedBall L r := by
    exact Filter.mem_of_superset (Filter.mem_inf_of_right (Filter.mem_principal_self _))
      (fun _ h => h)
  have hrestricted : Tendsto u f (𝓝 L) := by
    apply hK.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall hu)
    intro x _ hx
    exact hisolate x (hcluster x (hx.mono inf_le_left))
      (Metric.isClosed_closedBall.mem_of_mapClusterPt hx hinside)
  have hnext : Tendsto (fun n => u (n + 1)) f (𝓝 L) := by
    simpa only [Function.comp_def, ← hstep, (hg L hLS).2] using
      (hg L hLS).1.tendsto.comp hrestricted
  have hevent : ∀ᶠ n in atTop,
      u n ∈ Metric.closedBall L r → u (n + 1) ∈ Metric.ball L r := by
    exact Filter.mem_inf_principal.mp (hnext (Metric.ball_mem_nhds L hr))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
  obtain ⟨n, hn, hnball⟩ := Filter.frequently_atTop.mp
    (hL.frequently (Metric.ball_mem_nhds L hr)) N
  have hstay : ∀ m, n ≤ m → u m ∈ Metric.closedBall L r := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact Metric.ball_subset_closedBall hnball
    | succ m hm ih => exact Metric.ball_subset_closedBall (hN m (hn.trans hm) ih)
  refine ⟨L, hLS, hK.tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall hu) ?_⟩
  intro x _ hx
  exact hisolate x (hcluster x hx)
    (Metric.isClosed_closedBall.mem_of_mapClusterPt hx
      (Filter.eventually_atTop.mpr ⟨n, hstay⟩))


lemma correlation_bounds (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : NaturalDomain A) (i j : Fin 4) : -1 ≤ A i j ∧ A i j ≤ 1 := by
  have hs : A j i = A i j := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hA.1.isHermitian.eq
    simpa using h
  have hp := hA.1.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hm := hA.1.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, hA.2.1, hs] at hp hm
  constructor <;> linarith

lemma pearson_at_fixed (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A ∈ FixedPointSet 4) : ContinuousAt pearson A ∧ pearson A = A := by
  have hpos : ∀ i, rowLen A i ≠ 0 := fun i =>
    ne_of_gt (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) A hA.1 i)
  have hc : ∀ i, Continuous (fun B : Matrix (Fin 4) (Fin 4) ℝ => rowLen B i) := by
    intro i
    unfold rowLen rowLenSq
    fun_prop
  constructor
  · unfold pearson
    apply ContinuousAt.mul
    · apply ContinuousAt.mul
      · exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => by
          by_cases hij : i = j
          · subst j
            simpa only [diagonal_apply_eq, ContinuousAt] using (hc i).continuousAt.tendsto.inv₀ (hpos i)
          · simpa only [diagonal_apply_ne _ hij] using
              (continuousAt_const : ContinuousAt (fun _ : Matrix (Fin 4) (Fin 4) ℝ => (0 : ℝ)) A)
      · fun_prop
    · exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => by
        by_cases hij : i = j
        · subst j
          simpa only [diagonal_apply_eq, ContinuousAt] using (hc i).continuousAt.tendsto.inv₀ (hpos i)
        · simpa only [diagonal_apply_ne _ hij] using
            (continuousAt_const : ContinuousAt (fun _ : Matrix (Fin 4) (Fin 4) ℝ => (0 : ℝ)) A)
  · unfold pearson
    rw [hA.2]
    ext i j
    simp [D, diagonal_mul, mul_diagonal, hpos, mul_assoc]

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (S : Set (Matrix (Fin 4) (Fin 4) ℝ)),
  GC4.IsLegalOrbit R →
  S.Finite →
  S ⊆ FixedPointSet 4 →
  GC4.clusterSet R ⊆ S →
  ∃ L ∈ S, Tendsto R atTop (nhds L) := by
  intro R S hR hS hfixed hcluster
  let K : Set (Fin 4 → Fin 4 → ℝ) := Set.Icc (fun _ _ => -1) (fun _ _ => 1)
  apply finite_fixed_convergence (X := Fin 4 → Fin 4 → ℝ) R pearson K S isCompact_Icc
    (fun n => ?_) hS (fun L hL => ?_) (fun L hL => pearson_at_fixed L (hfixed hL)) hR.2
  · exact ⟨fun i j => (correlation_bounds (R n) (hR.1 n) i j).1,
      fun i j => (correlation_bounds (R n) (hR.1 n) i j).2⟩
  · apply hcluster
    exact Set.mem_iInter.mpr (mapClusterPt_atTop_iff_forall_mem_closure.mp hL)

end FixedPoints.Proofs.GC4.finite_sets_cluster_points
