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
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
import FixedPoints.Cards.GC4.representation_over_regular_simplex
import FixedPoints.Cards.GC4.condition_number_diverges
import FixedPoints.Cards.GC4.nonscalar_orbits_reach_boundary
import FixedPoints.Cards.GC4.scalar_metric_gives_t
import FixedPoints.Cards.FPC.complete_classification_dimensions_two_through_four
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
open Matrix Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.positive_kernel_limit_t_stationary

lemma simplex_exists : ∃ X : Matrix (Fin 4) (Fin 3) ℝ,
    GC4.IsRegularSimplexMatrix X := by
  obtain ⟨_, _, _, _, X, hGram, hunit, _⟩ :=
    FixedPoints.FPC.tetrahedral_fixed_point (by norm_num)
  refine ⟨X, hunit, ?_⟩
  intro i j hij
  have h := congrFun (congrFun hGram i) j
  norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    onesMat, hij] at h ⊢
  exact h.symm

lemma t_kernel_constant (w : Fin 4 → ℝ) (hw : FPC.T *ᵥ w = 0) :
    ∀ i, w i = w 0 := by
  intro i
  simp only [FPC.T, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hw
  have hi := congrFun hw i
  have h0 := congrFun hw 0
  simp [onesMat, Matrix.mulVec, dotProduct] at hi h0
  linarith

lemma t_not_boundary (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hlim : Filter.Tendsto R Filter.atTop (nhds FPC.T)) :
    ¬ GC4.ApproachesLowerDimBoundary R 4 := by
  intro hb
  have hmem : FPC.T ∈ GC4.clusterSet R := by
    rw [GC4.clusterSet, Set.mem_iInter]
    intro N
    apply isClosed_closure.mem_of_tendsto hlim
    exact Filter.eventually_atTop.2 ⟨N, fun n hn =>
      subset_closure ⟨n, hn, rfl⟩⟩
  have hrank : FPC.T.rank = 3 :=
    (FixedPoints.FPC.tetrahedral_fixed_point (by norm_num)).2.2.2.1
  rcases hb FPC.T hmem with hlow | ⟨_, w, hwne, hwker, hwnonneg, hwcard⟩
  · omega
  · have hconst := t_kernel_constant w hwker
    have hwpos : 0 < w 0 := by
      by_contra h
      have hz : w 0 = 0 := le_antisymm (le_of_not_gt h) (hwnonneg 0)
      apply hwne
      funext i
      exact (hconst i).trans hz
    have hs : {i | 0 < w i} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro i
      change 0 < w i
      rw [hconst i]
      exact hwpos
    rw [hs] at hwcard
    norm_num at hwcard

lemma initial_eq_t (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hlegal : GC4.IsLegalOrbit R)
    (hkernel : ∀ k : ℕ, (R k).rank = 3 ∧
      ∃ w : Fin 4 → ℝ,
        LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
        GC4.HasPositiveSupport w 4)
    (hlim : Filter.Tendsto R Filter.atTop (nhds FPC.T)) :
    R 0 = FPC.T := by
  classical
  obtain ⟨X, hX⟩ := simplex_exists
  have hmetrics : ∀ k, ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      GC4.IsSimplexMetric X (R k) M := by
    intro k
    obtain ⟨hrank, w, hker, hw⟩ := hkernel k
    have hwker : R k *ᵥ w = 0 := by
      change w ∈ LinearMap.ker (R k).mulVecLin
      rw [hker]
      exact Submodule.subset_span (Set.mem_singleton w)
    obtain ⟨M, hM, _⟩ := FixedPoints.GC4.representation_over_regular_simplex
      X (R k) hX ⟨(hlegal.1 k).1, (hlegal.1 k).2.1⟩ hrank ⟨w, hw, hwker⟩
    exact ⟨M, hM⟩
  choose M hM using hmetrics
  by_contra hne
  have hscalar : ¬ ∃ c : ℝ, M 0 = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rintro ⟨c, hc⟩
    have hcpos : 0 < c := by
      have hp := (hM 0).2.1.diag_pos (i := (0 : Fin 3))
      simpa [hc] using hp
    exact hne (FixedPoints.GC4.scalar_metric_gives_t X (R 0) (M 0)
      (hM 0) ⟨c, hcpos, hc⟩)
  have hdiv := FixedPoints.GC4.condition_number_diverges X R M hlegal hM
    (fun ⟨c, _, hc⟩ => hscalar ⟨c, hc⟩)
  have hb := (FixedPoints.GC4.nonscalar_orbits_reach_boundary R X M
    hlegal hM hscalar hdiv).1
  exact t_not_boundary R hlim hb

theorem solution_weak :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k : ℕ, (R k).rank = 3 ∧
    ∃ w : Fin 4 → ℝ,
      LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
      GC4.HasPositiveSupport w 4) →
  Filter.Tendsto R Filter.atTop (nhds FPC.T) →
  ∀ k : ℕ, R k = FPC.T := by
  intro R hlegal hkernel hlim k
  let S : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun n => R (n + k)
  have hslegal : GC4.IsLegalOrbit S := by
    refine ⟨fun n => hlegal.1 (n + k), ?_⟩
    intro n
    simpa [S, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlegal.2 (n + k)
  have hskernel : ∀ n : ℕ, (S n).rank = 3 ∧
      ∃ w : Fin 4 → ℝ,
        LinearMap.ker (S n).mulVecLin = Submodule.span ℝ {w} ∧
        GC4.HasPositiveSupport w 4 := fun n => hkernel (n + k)
  have hslim : Filter.Tendsto S Filter.atTop (nhds FPC.T) :=
    hlim.comp (Filter.tendsto_add_atTop_nat k)
  simpa [S] using initial_eq_t S hslegal hskernel hslim

/-! ### The statement of the revision of 2026-11-12 (151a4ae)

`solution_weak` above is the statement this card had before that revision; `solution` below is the statement it has now. -/

lemma orbit_eq_t_of_initial_eq_t
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (h0 : R 0 = FPC.T) :
    ∀ k : ℕ, R k = FPC.T := by
  have hmem : FPC.T ∈ FixedPointSet 4 :=
    (FixedPoints.FPC.tetrahedral_fixed_point (by norm_num)).2.1
  have hfixed : pearson FPC.T = FPC.T :=
    ((FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four.fixed_iff
      (by norm_num) FPC.T).mp hmem).2
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    calc
      R (k + 1) = pearson (R k) := hR.2 k
      _ = pearson FPC.T := congrArg pearson ih
      _ = FPC.T := hfixed

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      (∀ k : ℕ, (R k).rank = 3 ∧
        ∃ w : Fin 4 → ℝ,
          LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
          GC4.HasPositiveSupport w 4) →
      (Filter.Tendsto R Filter.atTop (nhds FPC.T) ↔ R 0 = FPC.T) ∧
      (R 0 = FPC.T → ∀ k : ℕ, R k = R 0) := by
  intro R hR hkernel
  constructor
  · constructor
    · intro hlim
      exact solution_weak R hR hkernel hlim 0
    · intro h0
      have hconst : R = fun _ : ℕ => FPC.T :=
        funext (orbit_eq_t_of_initial_eq_t R hR h0)
      rw [hconst]
      exact tendsto_const_nhds
  · intro h0 k
    exact (orbit_eq_t_of_initial_eq_t R hR h0 k).trans h0.symm

end FixedPoints.Proofs.GC4.positive_kernel_limit_t_stationary
