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
import FixedPoints.Cards.GC4.convergence_positive_support_three
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
open Matrix Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.support_three_limit_not_q_or_t

lemma U_support (w : Fin 4 → ℝ) (hw : w ≠ 0)
    (hker : FPC.U *ᵥ w = 0) (hpos : ∀ i, 0 ≤ w i) :
    3 ≤ {i | 0 < w i}.ncard := by
  have heq := fun i => congrFun hker i
  have h0 := heq 0
  have h1 := heq 1
  have h3 := heq 3
  norm_num [FPC.U, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h3
  have h01 : w 1 = w 0 := by linarith
  have h02 : w 2 = w 0 := by linarith
  have hw0 : 0 < w 0 := by
    by_contra hn
    have hz : w 0 = 0 := le_antisymm (le_of_not_gt hn) (hpos 0)
    apply hw
    ext i
    fin_cases i <;> simp_all
  have hs : ({0, 1, 2} : Set (Fin 4)) ⊆ {i | 0 < w i} := by
    intro i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl
    · exact hw0
    · simpa [h01] using hw0
    · simpa [h02] using hw0
  have hc := Set.ncard_le_ncard hs
  norm_num at hc
  exact hc

lemma orb_U_support (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L ∈ FPC.Orb FPC.U)
    (w : Fin 4 → ℝ) (hw : w ≠ 0) (hker : L *ᵥ w = 0)
    (hpos : ∀ i, 0 ≤ w i) : 3 ≤ {i | 0 < w i}.ncard := by
  rcases hL with ⟨π, rfl⟩
  have hk : FPC.U *ᵥ (w ∘ π.symm) = 0 := by
    rw [Matrix.submatrix_mulVec_equiv] at hker
    ext i
    simpa using congrFun hker (π.symm i)
  have hn : w ∘ π.symm ≠ 0 := by
    intro h
    apply hw
    ext i
    simpa using congrFun h (π i)
  have hs := U_support (w ∘ π.symm) hn hk (fun i => hpos (π.symm i))
  have hc : {i | 0 < (w ∘ π.symm) i}.ncard = {i | 0 < w i}.ncard :=
    Set.ncard_preimage_of_injective_subset_range (s := {i : Fin 4 | 0 < w i})
      π.symm.injective
      (fun i _ => π.symm.surjective i)
  rwa [hc] at hs

lemma T_support (w : Fin 4 → ℝ) (hw : w ≠ 0)
    (hker : FPC.T *ᵥ w = 0) (hpos : ∀ i, 0 ≤ w i) :
    3 ≤ {i | 0 < w i}.ncard := by
  have h0 := congrFun hker 0
  have h1 := congrFun hker 1
  have h2 := congrFun hker 2
  have h3 := congrFun hker 3
  norm_num [FPC.T, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    onesMat, Matrix.one_apply] at h0 h1 h2 h3
  have heq : ∀ i, w i = w 0 := by
    intro i
    fin_cases i <;> dsimp <;> linarith
  have hw0 : 0 < w 0 := by
    by_contra hn
    have hz : w 0 = 0 := le_antisymm (le_of_not_gt hn) (hpos 0)
    apply hw
    ext i
    simp [heq i, hz]
  have hs : {i | 0 < w i} = Set.univ := by
    ext i
    simp [heq i, hw0]
  rw [hs]
  norm_num

lemma limit_mem_cluster (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (L : Matrix (Fin 4) (Fin 4) ℝ)
    (h : Filter.Tendsto R Filter.atTop (nhds L)) : L ∈ GC4.clusterSet R := by
  apply Set.mem_iInter.mpr
  intro N
  apply mem_closure_of_tendsto h
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  exact ⟨k, hk, rfl⟩

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  ¬ GC4.IsStationary R →
  (∀ k : ℕ, (R k).rank = 3 ∧
    ∃ w : Fin 4 → ℝ,
      LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
      GC4.HasPositiveSupport w 3) →
  (∀ L : Matrix (Fin 4) (Fin 4) ℝ,
    L ∈ FPC.Orb FPC.U → ¬ Filter.Tendsto R Filter.atTop (nhds L)) ∧
  ¬ Filter.Tendsto R Filter.atTop (nhds FPC.T) := by
  classical
  intro R hR hns hker
  have hstep : ∃ k : ℕ, R (k + 1) ≠ R k := by
    simpa only [GC4.IsStationary, not_forall] using hns
  have hb := (FixedPoints.GC4.convergence_positive_support_three R hR hker hstep).1
  constructor
  · intro L hL hlim
    have hr := (FixedPoints.FPC.four_triangle_orthogonal_point_fixed_points
      (by norm_num)).2 L hL |>.1
    rcases hb L (limit_mem_cluster R L hlim) with hrank | ⟨_, w, hw, hk, hp, hs⟩
    · omega
    · have hc := orb_U_support L hL w hw hk hp
      omega
  · intro hlim
    have hr : FPC.T.rank = 3 :=
      (FixedPoints.FPC.tetrahedral_fixed_point (by norm_num)).2.2.2.1
    rcases hb FPC.T (limit_mem_cluster R FPC.T hlim) with
      hrank | ⟨_, w, hw, hk, hp, hs⟩
    · omega
    · have hc := T_support w hw hk hp
      omega

end FixedPoints.Proofs.GC4.support_three_limit_not_q_or_t
