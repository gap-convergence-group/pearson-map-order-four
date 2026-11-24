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
import FixedPoints.Cards.GC4.volume_monotonicity
import FixedPoints.Cards.GC4.capture_at_q
import FixedPoints.Cards.GC4.convergence_antipodal_sector
import FixedPoints.Cards.GC4.capture_lower_rank_cluster_points
import FixedPoints.Cards.GC4.matrix_form_antipodal_pair
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.convergence_positive_support_three


lemma volume_constant_on_step_at_cluster
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ k, (R k).rank = 3)
    (hs : ∀ k, ∃ w : Fin 4 → ℝ,
      LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
      HasPositiveSupport w 3 ∧ w 3 = 0)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L ∈ clusterSet R) :
    supportThreeVolume (pearson L) = supportThreeVolume L := by
  have hmono : Antitone (fun k => supportThreeVolume (R k)) :=
    antitone_nat_of_succ_le (fun k =>
      (FixedPoints.GC4.volume_monotonicity R hR hr hs k).1)
  have hb : BddBelow (Set.range (fun k => supportThreeVolume (R k))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact le_of_lt (FixedPoints.Proofs.GC4.volume_monotonicity.volume_positive
      (R k) (hR.1 k).1 (hs k).choose (hs k).choose_spec.1
      (hs k).choose_spec.2.1 (hs k).choose_spec.2.2)
  have ht := tendsto_atTop_ciInf hmono hb
  obtain ⟨φ, hφ, hlim⟩ := FixedPoints.Proofs.GC4.capture_at_q.subseq_of_mem hL
  have hlim' := (FixedPoints.GC4.cluster_set_forward_invariant R hR).2.2 φ L hφ hlim
  have hV := FixedPoints.Proofs.GC4.capture_at_q.V_cont
  have h₁ := (hV.tendsto L).comp hlim
  have h₂ := (hV.tendsto (pearson L)).comp hlim'
  have ht₁ := ht.comp hφ.tendsto_atTop
  have ht₂ := ht.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  exact (tendsto_nhds_unique h₂ ht₂).trans (tendsto_nhds_unique h₁ ht₁).symm

lemma canonical_cluster_alternative
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ k, (R k).rank = 3)
    (hs : ∀ k, ∃ w : Fin 4 → ℝ,
      LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
      HasPositiveSupport w 3 ∧ w 3 = 0)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L ∈ clusterSet R) :
    L = FPC.U ∨ L.rank ≤ 2 ∨
      (L.rank = 3 ∧ ∃ w : Fin 4 → ℝ, w ≠ 0 ∧ L *ᵥ w = 0 ∧
        (∀ i, 0 ≤ w i) ∧ {i | 0 < w i}.ncard < 3) := by
  classical
  have hrL := (FixedPoints.GC4.rank_cluster_set R hR).1 L hL
  by_cases hlow : L.rank ≤ 2
  · exact Or.inr (Or.inl hlow)
  have hr3 : L.rank = 3 := by omega
  choose v hker hv hv3 using hs
  have hpos := fun n => FixedPoints.Proofs.GC4.volume_monotonicity.support_positive
    (v n) (hv n) (hv3 n)
  have hsign : ∀ n i,
      (0 < v n i ↔ 0 < (![1, 1, 1, 0] : Fin 4 → ℝ) i) ∧
      (v n i < 0 ↔ (![1, 1, 1, 0] : Fin 4 → ℝ) i < 0) := by
    intro n i
    have h0 := hpos n 0
    have h1 := hpos n 1
    have h2 := hpos n 2
    fin_cases i <;> simp_all [not_lt.mpr ((hv n).1 0), not_lt.mpr ((hv n).1 1), not_lt.mpr ((hv n).1 2)]
  have hRv : ∀ n, R n *ᵥ v n = 0 := by
    intro n
    have h := Submodule.mem_span_singleton_self (R := ℝ) (v n)
    rw [← hker n] at h
    exact h
  obtain ⟨φ, _, hlim⟩ := FixedPoints.Proofs.GC4.capture_at_q.subseq_of_mem hL
  obtain ⟨u, _, _, hun, hLu, hupos, _, huzero, _⟩ :=
    FixedPoints.Proofs.GC4.capture_at_q.limit_kernel R v ![1, 1, 1, 0]
      (by norm_num) hRv hsign hlim
  have hu3 : u 3 = 0 := huzero 3 (by simp)
  have hunn : ∀ i, 0 ≤ u i := by
    intro i
    fin_cases i
    · exact hupos 0 (by simp)
    · exact hupos 1 (by simp)
    · exact hupos 2 (by simp)
    · exact le_of_eq hu3.symm
  have hune : u ≠ 0 := by
    intro he
    rw [he, norm_zero] at hun
    norm_num at hun
  have hucard : {i | 0 < u i}.ncard ≤ 3 := by
    have hsub : {i | 0 < u i} ⊆ ({0, 1, 2} : Set (Fin 4)) := by
      intro i hi
      fin_cases i <;> simp_all
    have hh := Set.ncard_le_ncard hsub
    norm_num at hh
    exact hh
  by_cases hfull : {i | 0 < u i}.ncard = 3
  · apply Or.inl
    exact (FixedPoints.Proofs.GC4.volume_monotonicity.one_step L
      (FixedPoints.Proofs.GC4.convergence_antipodal_sector.cluster_natural R hR L hL)
      hr3 u (FixedPoints.Proofs.GC4.capture_at_q.ker_eq_span L hr3 u hune hLu)
      ⟨hunn, hfull⟩ hu3).2 (volume_constant_on_step_at_cluster R hR hr
        (fun k => ⟨v k, hker k, hv k, hv3 k⟩) L hL)
  · exact Or.inr (Or.inr ⟨hr3, u, hune, hLu, hunn, by omega⟩)

lemma canonical_boundary_or_convergence
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ k, (R k).rank = 3)
    (hs : ∀ k, ∃ w : Fin 4 → ℝ,
      LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
      HasPositiveSupport w 3 ∧ w 3 = 0) :
    ApproachesLowerDimBoundary R 3 ∨
      ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  classical
  by_cases hU : FPC.U ∈ clusterSet R
  · exact Or.inr (FixedPoints.GC4.capture_at_q R hR
      ⟨FPC.U, hU, Equiv.refl (Fin 4), rfl⟩)
  · apply Or.inl
    intro L hL
    rcases canonical_cluster_alternative R hR hr hs L hL with he | he
    · exact False.elim (hU (he ▸ hL))
    · exact he


lemma product_cube_bound (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  have hg := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin 3))
    (fun _ => (1 : ℝ)) ![x, y, z] (by simp)
    (by norm_num) (by intro i _; fin_cases i <;> simp_all)
  norm_num [Fin.sum_univ_three, Fin.prod_univ_three] at hg
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity : 0 ≤ x*y*z) _) hg 3
  have he : ((x*y*z) ^ (1/3 : ℝ)) ^ 3 = x*y*z := by
    simpa using (Real.rpow_inv_natCast_pow (x := x*y*z) (by positivity)
      (by norm_num : (3 : ℕ) ≠ 0))
  rw [he] at hp
  nlinarith only [hp]

lemma singular_three_square_bound (a b c : ℝ)
    (hdet : 1 + 2*a*b*c - a^2 - b^2 - c^2 = 0) :
    3/4 ≤ a^2+b^2+c^2 := by
  have hp := product_cube_bound (a^2) (b^2) (c^2)
    (sq_nonneg a) (sq_nonneg b) (sq_nonneg c)
  set s := a^2+b^2+c^2 with hs
  have he : (s-1)^2 = 4*(a*b*c)^2 := by
    have he : s-1 = 2*a*b*c := by dsimp [s]; linarith only [hdet]
    rw [he]
    ring
  have hg : 0 ≤ (4*s-3)*(s-3)^2 := by
    nlinarith only [hp, he]
  by_contra hn
  have ht : s < 3/4 := lt_of_not_ge hn
  have hneg : (4*s-3)*(s-3)^2 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
  linarith only [hg, hneg]

lemma volume_upper_bound (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : NaturalDomain R) (w₀ : Fin 4 → ℝ)
    (hker : LinearMap.ker R.mulVecLin = Submodule.span ℝ {w₀})
    (hw : HasPositiveSupport w₀ 3) (hw3 : w₀ 3 = 0) :
    supportThreeVolume R ≤ 3/4 := by
  have hp := FixedPoints.Proofs.GC4.volume_monotonicity.support_positive w₀ hw hw3
  have hne : w₀ ≠ 0 := by
    intro h
    have h0 := hp 0
    simp [h] at h0
  have hRw : R *ᵥ w₀ = 0 := by
    have h := Submodule.mem_span_singleton_self (R := ℝ) w₀
    rw [← hker] at h
    exact h
  have hs (i j : Fin 4) : R i j = R j i := by
    simpa using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A j i) hR.1.isHermitian.eq
  let a := R 0 1
  let b := R 0 2
  let c := R 1 2
  let u := R 0 3
  let v := R 1 3
  let w := R 2 3
  have hshape : R = !![1,a,b,u; a,1,c,v; b,c,1,w; u,v,w,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [a,b,c,u,v,w,hR.2.1]
    all_goals exact hs _ _
  have habc := FixedPoints.Proofs.GC4.volume_monotonicity.triangle_entry_bounds
    R hR.1 hR.2.1 w₀ hker hp
  change (-1<a ∧ a<1) ∧ (-1<b ∧ b<1) ∧ (-1<c ∧ c<1) at habc
  have hdet := FixedPoints.Proofs.GC4.capture_at_q.minor_zero R w₀ hne hRw 3 hw3
  norm_num [hshape, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove] at hdet
  have hsq : 3/4 ≤ a^2+b^2+c^2 := singular_three_square_bound a b c (by nlinarith only [hdet])
  let d : Fin 3 → ℝ := fun i =>
    (R.submatrix i.castSucc.succAbove i.castSucc.succAbove).det
  have hd : ∀ i, 0 ≤ d i := fun i =>
    (FixedPoints.Proofs.GC4.volume_monotonicity.principal_posDef R hR.1 w₀ hker
      i.castSucc (ne_of_gt (hp i))).det_pos.le
  have hd0 : d 0 ≤ 1-c^2 := by
    have h := FixedPoints.Proofs.GC4.volume_monotonicity.minor_gap_bound c v w habc.2.2
    convert h using 1
    norm_num [d,hshape,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
    ring
  have hd1 : d 1 ≤ 1-b^2 := by
    have h := FixedPoints.Proofs.GC4.volume_monotonicity.minor_gap_bound b u w habc.2.1
    convert h using 1
    norm_num [d,hshape,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
    ring
  have hd2 : d 2 ≤ 1-a^2 := by
    have h := FixedPoints.Proofs.GC4.volume_monotonicity.minor_gap_bound a u v habc.1
    convert h using 1
    norm_num [d,hshape,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
    ring
  have hg := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin 3))
    (fun _ => (1 : ℝ)) d (by simp) (by norm_num) (fun i _ => hd i)
  have hv : supportThreeVolume R ≤ (d 0 + d 1 + d 2)/3 := by
    simpa [supportThreeVolume, d, Fin.sum_univ_three] using hg
  linarith only [hv, hd0, hd1, hd2, hsq]

lemma volume_U : supportThreeVolume FPC.U = 3/4 := by
  norm_num [supportThreeVolume, Fin.prod_univ_three, FPC.U,
    Matrix.submatrix, Fin.succAbove, Matrix.det_fin_three]


lemma canonical_U_not_cluster
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ k, (R k).rank = 3)
    (hs : ∀ k, ∃ w : Fin 4 → ℝ,
      LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
      HasPositiveSupport w 3 ∧ w 3 = 0)
    (hne : ∃ k, R (k+1) ≠ R k) : FPC.U ∉ clusterSet R := by
  intro hU
  have hmono : Antitone (fun k => supportThreeVolume (R k)) :=
    antitone_nat_of_succ_le (fun k =>
      (FixedPoints.GC4.volume_monotonicity R hR hr hs k).1)
  obtain ⟨φ, hφ, hlim⟩ := FixedPoints.Proofs.GC4.capture_at_q.subseq_of_mem hU
  have hvlim := (FixedPoints.Proofs.GC4.capture_at_q.V_cont.tendsto FPC.U).comp hlim
  have hall : ∀ k, supportThreeVolume (R k) = 3/4 := by
    intro k
    obtain ⟨w, hk, hw, hw3⟩ := hs k
    apply le_antisymm (volume_upper_bound (R k) (hR.1 k) w hk hw hw3)
    rw [← volume_U]
    apply le_of_tendsto hvlim
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
    exact hmono hn
  obtain ⟨k, hk⟩ := hne
  apply hk
  rw [hR.2 k]
  exact ((FixedPoints.GC4.volume_monotonicity R hR hr hs k).2 (by rw [hall, hall])).1


lemma canonical_approaches_boundary
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ k, (R k).rank = 3)
    (hs : ∀ k, ∃ w : Fin 4 → ℝ,
      LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
      HasPositiveSupport w 3 ∧ w 3 = 0)
    (hne : ∃ k, R (k+1) ≠ R k) : ApproachesLowerDimBoundary R 3 := by
  intro L hL
  rcases canonical_cluster_alternative R hR hr hs L hL with h | h
  · exact False.elim (canonical_U_not_cluster R hR hr hs hne (h ▸ hL))
  · exact h

lemma nonnegative_kernel_support_two_le
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hdiag : ∀ i, M i i = 1)
    (w : Fin 4 → ℝ) (hw : w ≠ 0) (hMw : M *ᵥ w = 0)
    (hpos : ∀ i, 0 ≤ w i) : 2 ≤ {i | 0 < w i}.ncard := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hi' : 0 < w i := lt_of_le_of_ne (hpos i) (Ne.symm hi)
  by_contra hn
  have hsub : ({i | 0 < w i} : Set (Fin 4)).Subsingleton :=
    Set.ncard_le_one_iff_subsingleton.mp (by omega)
  have hz : ∀ j, j ≠ i → w j = 0 := by
    intro j hji
    by_contra hj
    exact hji (hsub (lt_of_le_of_ne (hpos j) (Ne.symm hj)) hi')
  have he := congrFun hMw i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at he
  rw [Finset.sum_eq_single i] at he
  · rw [hdiag i, one_mul] at he
    exact ne_of_gt hi' he
  · intro j _ hji
    rw [hz j hji, mul_zero]
  · simp


lemma antipodal_forward (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : NaturalDomain M) (hs : M ∈ antipodalSector) :
    pearson M ∈ antipodalSector := by
  obtain ⟨_, a, b, c, π, he⟩ := hs
  have hn := (FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 M hM
  refine ⟨⟨hn.1, hn.2.1⟩,
    FixedPoints.Proofs.GC4.convergence_antipodal_sector.pa a b c,
    FixedPoints.Proofs.GC4.convergence_antipodal_sector.pa b a c,
    FixedPoints.Proofs.GC4.convergence_antipodal_sector.pc a b c, π, ?_⟩
  rw [he, FixedPoints.Proofs.GC4.convergence_antipodal_sector.pearson_permutation,
    FixedPoints.Proofs.GC4.convergence_antipodal_sector.pearson_form]


lemma boundary_three_converges (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hb : ApproachesLowerDimBoundary R 3) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  obtain ⟨M, hMc⟩ := (FixedPoints.GC4.properties_cluster_set R hR).1
  rcases hb M hMc with hlow | ⟨hr, w, hw, hMw, hpos, hcard⟩
  · exact FixedPoints.GC4.capture_lower_rank_cluster_points R hR (Or.inl ⟨M,hMc,hlow⟩)
  have hM := FixedPoints.Proofs.GC4.convergence_antipodal_sector.cluster_natural R hR M hMc
  have hcard2 : {i | 0 < w i}.ncard = 2 := by
    have := nonnegative_kernel_support_two_le M hM.2.1 w hw hMw hpos
    omega
  obtain ⟨a,b,c,hform⟩ := FixedPoints.GC4.matrix_form_antipodal_pair M
    ⟨hM.1,hM.2.1⟩ hr ⟨w,
      FixedPoints.Proofs.GC4.capture_at_q.ker_eq_span M hr w hw hMw, hpos, hcard2⟩
  let S : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun n => (@pearson 4)^[n] M
  have hS : IsLegalOrbit S :=
    FixedPoints.Proofs.GC4.capture_lower_rank_cluster_points.iterate_legal M hM
  have hsector : ∀ n, S n ∈ antipodalSector := by
    intro n
    induction n with
    | zero => exact ⟨⟨hM.1,hM.2.1⟩,a,b,c,hform⟩
    | succ n ih => rw [hS.2 n]; exact antipodal_forward (S n) (hS.1 n) ih
  obtain ⟨L,hlim⟩ := FixedPoints.Proofs.GC4.convergence_antipodal_sector.solution_weak S hS hsector
  have hLc := FixedPoints.Proofs.GC4.capture_lower_rank_cluster_points.iterate_limit_cluster
    R hR M L hMc hlim
  by_cases hlow : L.rank ≤ 2
  · exact FixedPoints.GC4.capture_lower_rank_cluster_points R hR (Or.inl ⟨L,hLc,hlow⟩)
  have hrL : L.rank = 3 := by
    have := (FixedPoints.GC4.properties_cluster_set R hR).2.2.2 L hLc
    omega
  obtain ⟨P,hP,hconst⟩ := (FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector.solution_weak
    S hS hsector).mp ⟨L,hlim,hrL⟩
  have hMP : M = P := hconst 0
  exact FixedPoints.GC4.capture_lower_rank_cluster_points R hR
    (Or.inr ⟨M,hMc,hMP ▸ hP⟩)


lemma positive_card_permutation (w : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    {i | 0 < (w ∘ π) i}.ncard = {i | 0 < w i}.ncard := by
  exact Set.ncard_preimage_of_injective_subset_range (s := {i | 0 < w i}) π.injective
    (by rw [π.surjective.range_eq]; exact Set.subset_univ _)


lemma legal_permutation (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (π : Equiv.Perm (Fin 4)) :
    IsLegalOrbit (fun n => (R n).submatrix π π) := by
  refine ⟨fun n => FixedPoints.Proofs.GC4.capture_at_q.natural_perm (R n) (hR.1 n) π, ?_⟩
  intro n
  change (R (n+1)).submatrix π π = pearson ((R n).submatrix π π)
  rw [hR.2 n, FixedPoints.Proofs.GC4.capture_at_q.pearson_perm]


lemma canonical_permutation (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ n, (R n).rank = 3)
    (w : Fin 4 → ℝ) (hk : LinearMap.ker (R 0).mulVecLin = Submodule.span ℝ {w})
    (hw : HasPositiveSupport w 3) :
    ∃ π : Equiv.Perm (Fin 4), ∀ n, ∃ v : Fin 4 → ℝ,
      LinearMap.ker ((R n).submatrix π π).mulVecLin = Submodule.span ℝ {v} ∧
      HasPositiveSupport v 3 ∧ v 3 = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, w j = 0 := by
    by_contra! hn
    have he : {i | 0 < w i} = (Set.univ : Set (Fin 4)) := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_le_of_ne (hw.1 i) (Ne.symm (hn i))
    have hc := hw.2
    rw [he] at hc
    norm_num at hc
  let π : Equiv.Perm (Fin 4) := Equiv.swap 3 j
  obtain ⟨v, _, _, hv⟩ := FixedPoints.GC4.kernel_support_signs_persist R w hR (hr 0) hk
  have hv' := fun n => hv n (fun k _ => hr k)
  have hn : ∀ n i, 0 ≤ v n i := by
    intro n i
    apply le_of_not_gt
    intro hneg
    exact not_lt_of_ge (hw.1 i) (((hv' n).2.2 i).2.mp hneg)
  refine ⟨π, fun n => ⟨v n ∘ π, ?_, ?_, ?_⟩⟩
  · exact FixedPoints.Proofs.GC4.matrix_form_antipodal_pair.kernel_permuted
      (R n) (v n) (hv' n).1 π
  · refine ⟨fun i => hn n (π i), ?_⟩
    rw [positive_card_permutation]
    have he : {i | 0 < v n i} = {i | 0 < w i} :=
      Set.ext (fun i => ((hv' n).2.2 i).1)
    rw [he, hw.2]
  · have hz : v n j = 0 := by
      apply le_antisymm _ (hn n j)
      apply le_of_not_gt
      intro hpos
      have hh := ((hv' n).2.2 j).1.mp hpos
      simp [hj] at hh
    simpa [π] using hz


lemma boundary_of_permutation (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (π : Equiv.Perm (Fin 4))
    (hb : ApproachesLowerDimBoundary (fun n => (R n).submatrix π π) 3) :
    ApproachesLowerDimBoundary R 3 := by
  intro L hL
  obtain ⟨φ, hφ, hlim⟩ := FixedPoints.Proofs.GC4.capture_at_q.subseq_of_mem hL
  have hc : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.submatrix π π) :=
    continuous_id.matrix_submatrix _ _
  have hLc : L.submatrix π π ∈ clusterSet (fun n => (R n).submatrix π π) :=
    FixedPoints.Proofs.GC4.capture_at_q.mem_of_subseq hφ ((hc.tendsto L).comp hlim)
  rcases hb _ hLc with hlow | ⟨hr, w, hw, hLw, hpos, hcard⟩
  · exact Or.inl (by simpa only [Matrix.rank_submatrix] using hlow)
  · refine Or.inr ⟨by simpa only [Matrix.rank_submatrix] using hr, w ∘ π.symm, ?_, ?_,
      fun i => hpos (π.symm i), ?_⟩
    · intro he
      apply hw
      ext i
      simpa using congrFun he (π i)
    · rw [Matrix.submatrix_mulVec_equiv] at hLw
      ext i
      simpa using congrFun hLw (π.symm i)
    · rwa [positive_card_permutation]


theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k : ℕ, (R k).rank = 3 ∧
    ∃ w : Fin 4 → ℝ,
      LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w} ∧
      GC4.HasPositiveSupport w 3) →
  (∃ k : ℕ, R (k + 1) ≠ R k) →
  GC4.ApproachesLowerDimBoundary R 3 ∧
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  intro R hR hs hnonstationary
  have hr : ∀ n, (R n).rank = 3 := fun n => (hs n).1
  obtain ⟨w, hker, hw⟩ := (hs 0).2
  obtain ⟨π, hcanonical⟩ := canonical_permutation R hR hr w hker hw
  let S : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun n => (R n).submatrix π π
  have hS : IsLegalOrbit S := legal_permutation R hR π
  have hrS : ∀ n, (S n).rank = 3 := by
    intro n
    simpa only [S, Matrix.rank_submatrix] using hr n
  have hneS : ∃ k, S (k+1) ≠ S k := by
    obtain ⟨k,hk⟩ := hnonstationary
    refine ⟨k, fun he => hk ?_⟩
    have hh := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ =>
      A.submatrix π.symm π.symm) he
    ext i j
    simpa [S] using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) hh
  have hb := boundary_of_permutation R π
    (canonical_approaches_boundary S hS hrS hcanonical hneS)
  exact ⟨hb, boundary_three_converges R hR hb⟩

end FixedPoints.Proofs.GC4.convergence_positive_support_three
