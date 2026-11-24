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
import FixedPoints.Cards.GC4.capture_at_q
import FixedPoints.Cards.GC4.convergence_antipodal_sector
import FixedPoints.Cards.GC4.only_rank_three_limits_antipodal_sector
import FixedPoints.Cards.GC4.matrix_form_antipodal_pair
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
import FixedPoints.Cards.GC4.capture_lower_rank_cluster_points
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.boundary_capture


lemma normalize_relation (M : Matrix (Fin 4) (Fin 4) ℝ)
    (w : Fin 4 → ℝ) (hw : w ≠ 0) (hker : M *ᵥ w = 0)
    (hnn : ∀ i, 0 ≤ w i) (hz : w 3 = 0) :
    ∃ u : Fin 4 → ℝ, ‖u‖ = 1 ∧ (∀ i, 0 ≤ u i) ∧
      M *ᵥ u = 0 ∧ u 3 = 0 := by
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_, ?_⟩
  · simp [norm_smul, norm_ne_zero_iff.mpr hw]
  · intro i
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg w)) (hnn i)
  · rw [mulVec_smul, hker, smul_zero]
  · simp [hz]

def boundaryPairs (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) :
    Set (Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ)) :=
  {p | p.1 ∈ clusterSet R ∧ ‖p.2‖ = 1 ∧ (∀ i, 0 ≤ p.2 i) ∧
    p.1 *ᵥ p.2 = 0 ∧ p.2 3 = 0}

lemma boundaryPairs_compact (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) : IsCompact (boundaryPairs R) := by
  have hc : IsClosed (boundaryPairs R) := by
    apply IsClosed.inter
      ((FixedPoints.Proofs.GC4.capture_lower_rank_cluster_points.cluster_closed R).preimage
        continuous_fst)
    apply IsClosed.inter (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const)
    apply IsClosed.inter
    · have h := isClosed_iInter (fun i : Fin 4 =>
        (show IsClosed {p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) | 0 ≤ p.2 i} from
          isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)))
      rw [Set.iInter_ofPred] at h
      simpa only [Set.ofPred] using h
    · exact (isClosed_eq (continuous_fst.matrix_mulVec continuous_snd) continuous_const).inter
        (isClosed_eq ((continuous_apply 3).comp continuous_snd) continuous_const)
  apply ((FixedPoints.GC4.properties_cluster_set R hR).2.1.prod
    (isCompact_sphere (0 : Fin 4 → ℝ) 1)).of_isClosed_subset hc
  intro p hp
  exact ⟨hp.1, by simpa using hp.2.1⟩

lemma boundaryPairs_forward (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (M : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ)
    (hu : (M, u) ∈ boundaryPairs R) :
    ∃ v : Fin 4 → ℝ, (pearson M, v) ∈ boundaryPairs R := by
  obtain ⟨hM, hunorm, hnn, hker, hz⟩ := hu
  dsimp only at hM hunorm hnn hker hz
  have hnatural :=
    FixedPoints.Proofs.GC4.convergence_antipodal_sector.cluster_natural R hR M hM
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) M hnatural
  have hune : u ≠ 0 := by
    intro h
    simp [h] at hunorm
  have hvne : D M *ᵥ u ≠ 0 := by
    intro h
    apply hune
    ext i
    have hi := congrFun h i
    simpa [D, mulVec_diagonal, (hd i).ne'] using hi
  have hvker : pearson M *ᵥ (D M *ᵥ u) = 0 :=
    FixedPoints.Proofs.GC4.capture_at_q.pearson_kernel M hnatural u hker
  have hvnn : ∀ i, 0 ≤ (D M *ᵥ u) i := by
    intro i
    simpa [D, mulVec_diagonal] using mul_nonneg (hd i).le (hnn i)
  have hvzero : (D M *ᵥ u) 3 = 0 := by simp [D, mulVec_diagonal, hz]
  obtain ⟨v, hv⟩ := normalize_relation (pearson M) (D M *ᵥ u) hvne hvker hvnn hvzero
  exact ⟨v, (FixedPoints.GC4.properties_cluster_set R hR).2.2.1 M hM, hv⟩

lemma support_two_or_three (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hdiag : ∀ i, L i i = 1) (w : Fin 4 → ℝ) (s : ℕ)
    (hw : w ≠ 0) (hker : L *ᵥ w = 0) (hpos : HasPositiveSupport w s)
    (hz : ∃ i, w i = 0) : s = 2 ∨ s = 3 := by
  classical
  have hupper : s < 4 := by
    rw [← hpos.2]
    have hne : {i : Fin 4 | 0 < w i} ≠ Set.univ := by
      obtain ⟨i, hi⟩ := hz
      intro heq
      have hm : i ∈ {i : Fin 4 | 0 < w i} := heq ▸ Set.mem_univ i
      simp [hi] at hm
    simpa using Set.ncard_lt_card hne
  have hlower : 2 ≤ s := by
    by_contra h
    have hsmall : {i : Fin 4 | 0 < w i}.Subsingleton :=
      Set.ncard_le_one_iff_subsingleton.mp (by rw [hpos.2]; omega)
    obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra hn
      push Not at hn
      apply hw
      ext j
      exact le_antisymm (hn j) (hpos.1 j)
    have hzero : ∀ j, j ≠ i → w j = 0 := by
      intro j hji
      apply le_antisymm _ (hpos.1 j)
      by_contra hn
      exact hji (hsmall (lt_of_not_ge hn) hi)
    have he := congrFun hker i
    have hsum : (L *ᵥ w) i = w i := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single i]
      · rw [hdiag, one_mul]
      · intro j _ hji
        rw [hzero j hji, mul_zero]
      · simp
    rw [hsum] at he
    exact (ne_of_gt hi) he
  omega

lemma sector_forward (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : NaturalDomain L) (hsector : L ∈ antipodalSector) :
    pearson L ∈ antipodalSector := by
  have hnext := (FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 L hL
  refine ⟨⟨hnext.1, hnext.2.1⟩, ?_⟩
  obtain ⟨_, a, b, c, π, hπ⟩ := hsector
  rw [hπ, FixedPoints.Proofs.GC4.convergence_antipodal_sector.pearson_permutation,
    FixedPoints.Proofs.GC4.convergence_antipodal_sector.pearson_form]
  exact ⟨_, _, _, π, rfl⟩

lemma support_two_reduction (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L ∈ clusterSet R) (hrank : L.rank = 3)
    (w : Fin 4 → ℝ) (hw : w ≠ 0) (hker : L *ᵥ w = 0)
    (hpos : HasPositiveSupport w 2) :
    (∃ P ∈ clusterSet R, P.rank ≤ 2) ∨
      (∃ P ∈ clusterSet R, P ∈ FPC.Orb FPC.V) := by
  have hnatural := FixedPoints.Proofs.GC4.convergence_antipodal_sector.cluster_natural R hR L hL
  have hspan := FixedPoints.Proofs.GC4.capture_at_q.ker_eq_span L hrank w hw hker
  have hsector : L ∈ antipodalSector := ⟨⟨hnatural.1, hnatural.2.1⟩,
    FixedPoints.GC4.matrix_form_antipodal_pair L ⟨hnatural.1, hnatural.2.1⟩ hrank
      ⟨w, hspan, hpos⟩⟩
  let S : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun n => (pearson^[n]) L
  have hstep : ∀ n, S (n + 1) = pearson (S n) := by
    intro n
    exact Function.iterate_succ_apply' pearson n L
  have hSnatural : ∀ n, NaturalDomain (S n) := by
    intro n
    induction n with
    | zero => exact hnatural
    | succ n ih =>
      rw [hstep]
      exact (FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 _ ih
  have hS : IsLegalOrbit S := ⟨hSnatural, hstep⟩
  have hSsector : ∀ n, S n ∈ antipodalSector := by
    intro n
    induction n with
    | zero => exact hsector
    | succ n ih => rw [hstep]; exact sector_forward _ (hSnatural n) ih
  obtain ⟨P, hP⟩ := FixedPoints.Proofs.GC4.convergence_antipodal_sector.solution_weak S hS hSsector
  have hScluster : ∀ n, S n ∈ clusterSet R := by
    intro n
    induction n with
    | zero => exact hL
    | succ n ih =>
      rw [hstep]
      exact (FixedPoints.GC4.cluster_set_forward_invariant R hR).1 ⟨_, ih, rfl⟩
  have hPcluster : P ∈ clusterSet R :=
    (FixedPoints.Proofs.GC4.boundary_principle.cluster_closed R).mem_of_tendsto hP
      (Eventually.of_forall hScluster)
  have hPrank := (FixedPoints.GC4.rank_cluster_set R hR).1 P hPcluster
  by_cases hsmall : P.rank ≤ 2
  · exact Or.inl ⟨P, hPcluster, hsmall⟩
  · have hthree : P.rank = 3 := by omega
    obtain ⟨Q, hQV, hQ⟩ :=
      (FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector.solution_weak S hS hSsector).mp ⟨P, hP, hthree⟩
    exact Or.inr ⟨Q, hQ 0 ▸ hL, hQV⟩

lemma capture_zero_last (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hne : (boundaryPairs R).Nonempty) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (𝓝 L) := by
  classical
  have hc : Continuous (fun p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) =>
      supportThreeVolume p.1) :=
    FixedPoints.Proofs.GC4.capture_at_q.V_cont.comp continuous_fst
  obtain ⟨⟨M, u⟩, hp, hmin⟩ :=
    (boundaryPairs_compact R hR).exists_isMinOn hne hc.continuousOn
  have ⟨hM, hunorm, hnn, hker, hz⟩ := hp
  dsimp only at hM hunorm hnn hker hz
  have hnatural :=
    FixedPoints.Proofs.GC4.convergence_antipodal_sector.cluster_natural R hR M hM
  by_cases hlow : M.rank ≤ 2
  · exact FixedPoints.GC4.capture_lower_rank_cluster_points R hR
      (Or.inl ⟨M, hM, hlow⟩)
  have hrank : M.rank = 3 := by
    have := (FixedPoints.GC4.rank_cluster_set R hR).1 M hM
    omega
  have hune : u ≠ 0 := by
    intro h
    simp [h] at hunorm
  have hsupport : HasPositiveSupport u {i | 0 < u i}.ncard := ⟨hnn, rfl⟩
  rcases support_two_or_three M hnatural.2.1 u _ hune hker hsupport ⟨3, hz⟩ with hs | hs
  · exact FixedPoints.GC4.capture_lower_rank_cluster_points R hR
      (support_two_reduction R hR M hM hrank u hune hker ⟨hnn, hs⟩)
  · have hspan := FixedPoints.Proofs.GC4.capture_at_q.ker_eq_span M hrank u hune hker
    have hstep := FixedPoints.Proofs.GC4.volume_monotonicity.one_step
      M hnatural hrank u hspan ⟨hnn, hs⟩ hz
    obtain ⟨v, hv⟩ := boundaryPairs_forward R hR M u hp
    have heq : supportThreeVolume (pearson M) = supportThreeVolume M :=
      le_antisymm hstep.1 (hmin (a := (pearson M, v)) hv)
    have hMU := hstep.2 heq
    exact FixedPoints.GC4.capture_at_q R hR
      ⟨M, hM, hMU.symm ▸ FixedPoints.Proofs.GC4.capture_at_q.U_mem_orb⟩


theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∃ L ∈ GC4.clusterSet R, L.rank = 3 ∧
    ∃ (w : Fin 4 → ℝ) (s : ℕ),
      w ≠ 0 ∧ L *ᵥ w = 0 ∧ GC4.HasPositiveSupport w s ∧
        ∃ i : Fin 4, w i = 0) →
  ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (𝓝 L) := by
  classical
  intro R hR hex
  obtain ⟨L, hL, _, w, _, hw, hker, hpos, i, hi⟩ := hex
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 3 i
  let L' := L.submatrix σ σ
  let w' : Fin 4 → ℝ := w ∘ σ
  have hw' : w' ≠ 0 := by
    intro h
    apply hw
    funext j
    have hj := congrFun h (σ.symm j)
    simpa [w'] using hj
  have hker' : L' *ᵥ w' = 0 := by
    dsimp [L', w']
    rw [Matrix.submatrix_mulVec_equiv]
    have he : (w ∘ σ) ∘ σ.symm = w := by
      funext j
      simp
    rw [he, hker]
    rfl
  have hz' : w' 3 = 0 := by simpa [w', σ] using hi
  obtain ⟨u, hu⟩ := normalize_relation L' w' hw' hker'
    (fun j => hpos.1 (σ j)) hz'
  refine FixedPoints.Proofs.GC4.capture_lower_rank_cluster_points.capture_permutation_orbit
    L' ?_ R hR ?_
  · intro S hS hL'
    exact capture_zero_last S hS ⟨(L', u), hL', hu⟩
  · refine ⟨L, hL, σ.symm, ?_⟩
    ext j k
    simp [L']

end FixedPoints.Proofs.GC4.boundary_capture
