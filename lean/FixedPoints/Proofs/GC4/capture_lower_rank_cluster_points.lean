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
import FixedPoints.Cards.GC4.neighborhood_s_captures_legal_orbits
import FixedPoints.Cards.CFP.classification_count_rank_one_fixed_points
import FixedPoints.Cards.GC4.quadratic_transverse_estimate
import FixedPoints.Cards.GC4.backward_chains_from_first_exits
import FixedPoints.Cards.GC4.no_nonstationary_return_c
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
import FixedPoints.Cards.GC4.convergence_antipodal_sector
import FixedPoints.Cards.GC4.only_rank_three_limits_antipodal_sector
import FixedPoints.Cards.GC4.limits_antipodal_sector_when_m_positive
import FixedPoints.Cards.GC4.properties_cluster_set
import FixedPoints.Cards.GC4.cluster_set_forward_invariant
import FixedPoints.Cards.GC4.other_fixed_points_rank_at_most_two
import FixedPoints.Cards.CFP.natural_domain_rank_forward_invariance
import FixedPoints.Cards.FPC.complete_four_dimensional_fixed_point_classification
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.capture_lower_rank_cluster_points


lemma cluster_natural (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L ∈ GC4.clusterSet R) : NaturalDomain L := by
  have htail : R '' Set.Ici 1 ⊆ GC4.K4 := by
    rintro _ ⟨k, hk, rfl⟩
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [hR.2 k]
      exact FixedPoints.GC4.f_takes_values_k4 (R k) (hR.1 k)
  have hLK : L ∈ GC4.K4 := closure_minimal htail
    (FixedPoints.GC4.k4_compact_invariant (R 0)).1.isClosed
    (Set.mem_iInter.mp hL 1)
  refine ⟨hLK.1.1, hLK.1.2, ?_⟩
  obtain ⟨i, j, _, hij⟩ := hLK.2
  intro heq
  rw [heq] at hij
  norm_num [onesMat] at hij

lemma rank_one_cluster_converges (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L ∈ GC4.clusterSet R) (hrank : L.rank = 1) :
    Tendsto R atTop (nhds L) := by
  have hnat := cluster_natural R hR L hL
  obtain ⟨s, hs, hLs⟩ :=
    ((FixedPoints.CFP.classification_count_rank_one_fixed_points 4 (by norm_num)).1 L).mp
      ⟨hnat.1, hnat.2.1, hrank⟩
  have hsign : L ∈ GC4.SignFixed := by
    refine ⟨s, hs, ?_, ?_, hLs⟩
    · intro heq
      apply hnat.2.2
      rw [hLs, heq]
      ext i j
      simp [Matrix.vecMulVec, ones, onesMat]
    · intro heq
      apply hnat.2.2
      rw [hLs, heq]
      ext i j
      simp [Matrix.vecMulVec, ones, onesMat]
  obtain ⟨U, hU, hcapture⟩ :=
    FixedPoints.GC4.neighborhood_s_captures_legal_orbits L hsign
  have hcluster : MapClusterPt L atTop R :=
    mapClusterPt_atTop_iff_forall_mem_closure.mpr (Set.mem_iInter.mp hL)
  exact hcapture R hR ((hcluster.frequently hU).exists)

lemma correlation_rank_pos (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L ∈ CFP.CorrelationMatrices 4) : 1 ≤ L.rank := by
  have heq : L.submatrix (fun _ : Fin 1 => (0 : Fin 4))
      (fun _ : Fin 1 => (0 : Fin 4)) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simpa using hL.2 0
  have h := Matrix.rank_submatrix_le L (fun _ : Fin 1 => (0 : Fin 4))
    (fun _ : Fin 1 => (0 : Fin 4))
  simpa [heq] using h

lemma nu_nonneg (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L.PosSemidef) : 0 ≤ GC4.nu L := by
  classical
  rw [GC4.nu, dite_eq_left hL.isHermitian]
  let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have he (i : Fin (Fintype.card (Fin 4))) :
      hL.isHermitian.eigenvalues (e i) = hL.isHermitian.eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [← he]
  exact hL.eigenvalues_nonneg _

lemma backward_quadratic_zero (a : ℕ → ℝ) (K b : ℝ)
    (hK : 0 < K) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, a n ≤ b) (hsmall : K * b ≤ 1 / 2)
    (hstep : ∀ n, a n ≤ K * (a (n + 1)) ^ 2) : a 0 = 0 := by
  have hhalf : ∀ n, a n ≤ (1 / 2 : ℝ) * a (n + 1) := by
    intro n
    have hbound : K * a (n + 1) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hb (n + 1)) hK.le).trans hsmall
    have hprod := mul_le_mul_of_nonneg_right hbound (ha (n + 1))
    nlinarith [hstep n]
  have hiter : ∀ n, a 0 ≤ (1 / 2 : ℝ) ^ n * a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := mul_le_mul_of_nonneg_left (hhalf n)
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
      calc
        a 0 ≤ (1 / 2 : ℝ) ^ n * a n := ih
        _ ≤ (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * a (n + 1)) := hm
        _ = (1 / 2 : ℝ) ^ (n + 1) * a (n + 1) := by rw [pow_succ]; ring
  have hbound : ∀ n, a 0 ≤ (1 / 2 : ℝ) ^ n * b := by
    intro n
    exact (hiter n).trans (mul_le_mul_of_nonneg_left (hb n)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n))
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * b) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const b
  exact le_antisymm (ge_of_tendsto' hlim hbound) (ha 0)

lemma backward_chain_nu_zero
    (L : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (K b : ℝ) (hK : 0 < K)
    (hL : ∀ n, NaturalDomain (L n))
    (hchain : ∀ n, pearson (L (n + 1)) = L n)
    (hbound : ∀ n, GC4.nu (L n) ≤ b)
    (hsmall : K * b ≤ 1 / 2)
    (hestimate : ∀ n,
      GC4.nu (pearson (L (n + 1))) ≤ K * GC4.nu (L (n + 1)) ^ 2) :
    GC4.nu (L 0) = 0 := by
  apply backward_quadratic_zero (fun n => GC4.nu (L n)) K b hK
    (fun n => nu_nonneg (L n) (hL n).1) hbound hsmall
  intro n
  simpa only [hchain n] using hestimate n

open FixedPoints.Proofs.GC4.backward_chains_from_first_exits

local instance instMetricMatCapture : MetricSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (MetricSpace (Fin 4 → Fin 4 → ℝ))

lemma cluster_forward (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) : Set.MapsTo pearson (clusterSet R) (clusterSet R) :=
  (FixedPoints.GC4.properties_cluster_set R hR).2.2.1

lemma cluster_closed (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) :
    IsClosed (clusterSet R) := isClosed_iInter (fun _ => isClosed_closure)

lemma iterate_legal (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : NaturalDomain M) :
    IsLegalOrbit (fun n => (@pearson 4)^[n] M) := by
  refine ⟨fun n => ((FixedPoints.CFP.natural_domain_rank_forward_invariance 4
    (by norm_num)).2.2.2.2 M hM n).1, ?_⟩
  intro n
  exact Function.iterate_succ_apply' _ _ _

lemma iterate_rank_le_two (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : NaturalDomain M) (hr : M.rank ≤ 2) :
    ∀ n, ((@pearson 4)^[n] M).rank ≤ 2 := by
  intro n
  induction n with
  | zero => exact hr
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hf := (FixedPoints.CFP.natural_domain_rank_forward_invariance 4 (by norm_num)).2.2.1
      _ ((iterate_legal M hM).1 n)
    rw [hf.1]
    exact hf.2.1.trans ((min_le_left _ _).trans ih)

lemma iterate_cluster (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M ∈ clusterSet R) : ∀ n, (@pearson 4)^[n] M ∈ clusterSet R := by
  intro n
  induction n with
  | zero => exact hM
  | succ n ih => rw [Function.iterate_succ_apply']; exact cluster_forward R hR ih

lemma iterate_limit_cluster (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (M L : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M ∈ clusterSet R) (hlim : Tendsto (fun n => (@pearson 4)^[n] M) atTop (𝓝 L)) :
    L ∈ clusterSet R :=
  (cluster_closed R).mem_of_tendsto hlim (Eventually.of_forall (iterate_cluster R hR M hM))

lemma nonconvergent_no_sign (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hn : ¬ ∃ L, Tendsto R atTop (𝓝 L)) :
    ∀ M ∈ clusterSet R, M ∉ SignFixed := by
  intro M hM hs
  exact hn ⟨M, FixedPoints.Proofs.GC4.boundary_principle.sign_cluster_converges R hR M hs hM⟩

lemma two_line_cluster_fixed (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hn : ¬ ∃ L, Tendsto R atTop (𝓝 L))
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M ∈ clusterSet R)
    (Y : Matrix (Fin 4) (Fin 2) ℝ) (hY : AreGramVectors M Y)
    (L₁ L₂ : Submodule ℝ (Fin 2 → ℝ)) (h₁ : IsPlanarLine L₁) (h₂ : IsPlanarLine L₂)
    (hall : ∀ i, Y i ∈ L₁ ∨ Y i ∈ L₂) : pearson M = M := by
  let K := clusterSet R
  have hnat := cluster_natural R hR
  have hns := nonconvergent_no_sign R hR hn
  have hf := cluster_forward R hR
  obtain ⟨g, s, c, hg, hcl, hcu, heq⟩ :=
    FixedPoints.Proofs.GC4.boundary_principle.two_line_encoding M Y hY L₁ L₂ h₁ h₂ hall
      (hnat M hM).2.2 (hns M hM)
  have hc : c ∈ FixedPoints.Proofs.GC4.boundary_principle.parameters K g s :=
    ⟨⟨hcl.le, hcu.le⟩, (show FixedPoints.Proofs.GC4.boundary_principle.liftMat g s c ∈ K from heq ▸ hM)⟩
  have hfc := FixedPoints.Proofs.GC4.boundary_principle.parameters_forward K hnat hf g s hg hc
  have he := FixedPoints.Proofs.GC4.boundary_principle.signature_subsingleton K
    (cluster_closed R) hnat hns hf g s hg hfc hc
  rw [heq, FixedPoints.Proofs.GC4.boundary_principle.lift_pearson g s c hg (hnat _ hc.2), he]

lemma first_exit_in_chart (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hn : ¬ ∃ L, Tendsto R atTop (𝓝 L))
    (K : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hK : K = FPC.A ∨ ∃ S ∈ isolatedFixedPoints, K = {S})
    (hcl : ∃ X ∈ clusterSet R, X ∈ K)
    (W : Set (Matrix (Fin 4) (Fin 4) ℝ)) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ L : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ n, L n ∈ clusterSet R) ∧ (∀ n, pearson (L (n + 1)) = L n) ∧
      (∀ n, L n ∈ W) ∧ pearson (L 0) ≠ L 0 := by
  obtain ⟨V₀, hV₀, hKV₀, hV⟩ :=
    FixedPoints.GC4.backward_chains_from_first_exits R K hR hn hK hcl
  obtain ⟨U, hU, hKU, hUc, hchain⟩ := hV (V₀ ∩ W)
    (hV₀.inter hW) (Set.subset_inter hKV₀ hKW) Set.inter_subset_left
  have hUV : U ⊆ V₀ ∩ W := subset_closure.trans hUc
  obtain ⟨L, hLc, hLs, hLU, hL₀, hne, _⟩ :=
    hchain U hU hKU Set.Subset.rfl hUV hUc
  refine ⟨L, hLc, ?_, ?_, hne⟩
  · intro n
    simpa using hLs (n + 1) (by omega)
  · intro n
    cases n with
    | zero => exact hL₀.1.2
    | succ n => exact (hUc (hLU (n + 1) (by omega))).2

lemma small_nu_neighborhood (S : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hS : ∀ A ∈ S, A ∈ CFP.CorrelationMatrices 4 ∧ A.rank ≤ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ W : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen W ∧ S ⊆ W ∧
      ∀ R ∈ W, R.PosSemidef → nu R < ε := by
  let W : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    ⋃ A : S, ⋂ i : Fin 4, ⋂ j : Fin 4, {R | |R i j - A.val i j| < ε / 8}
  refine ⟨W, ?_, ?_, ?_⟩
  · apply isOpen_iUnion
    intro A
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt (by fun_prop) continuous_const
  · intro A hA
    apply Set.mem_iUnion.mpr
    refine ⟨⟨A, hA⟩, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
    intro _ _
    positivity
  · intro R hRW hR
    obtain ⟨A, hA⟩ := Set.mem_iUnion.mp hRW
    have hb := nu_le_of_rank_two_approx R A.val hR (hS A.val A.property).1
      (hS A.val A.property).2 (ε / 8) (by positivity)
      (fun i j => (Set.mem_iInter.mp (Set.mem_iInter.mp hA i) j).le)
    linarith

lemma rank_two_first_exit (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hn : ¬ ∃ L, Tendsto R atTop (𝓝 L))
    (K S : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hK : K = FPC.A ∨ ∃ A ∈ isolatedFixedPoints, K = {A})
    (hKS : K ⊆ S) (hS : S ∈ rankTwoFixedSets)
    (hSr : ∀ A ∈ S, A ∈ CFP.CorrelationMatrices 4 ∧ A.rank ≤ 2)
    (hcl : ∃ X ∈ clusterSet R, X ∈ K)
    (W : Set (Matrix (Fin 4) (Fin 4) ℝ)) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ L : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ n, L n ∈ clusterSet R) ∧ (∀ n, pearson (L (n + 1)) = L n) ∧
      (∀ n, L n ∈ W ∧ (L n).rank ≤ 2) ∧ pearson (L 0) ≠ L 0 := by
  obtain ⟨C, V, hC, hV, hSV, hest⟩ := FixedPoints.GC4.quadratic_transverse_estimate S hS
  let b := 1 / (2 * C)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨Vn, hVn, hSVn, hsmall⟩ := small_nu_neighborhood S hSr b hb
  obtain ⟨L, hLc, hLs, hLW, hne⟩ := first_exit_in_chart R hR hn K hK hcl
    (W ∩ V ∩ Vn) ((hW.inter hV).inter hVn)
    (fun A hA => ⟨⟨hKW hA, hSV (hKS hA)⟩, hSVn (hKS hA)⟩)
  have hz : ∀ n, nu (L n) = 0 := by
    intro n
    apply backward_chain_nu_zero (fun j => L (n + j)) C b hC
      (fun j => cluster_natural R hR _ (hLc _))
      (fun j => by simpa [Nat.add_assoc] using hLs (n + j))
      (fun j => (hsmall _ (hLW _).2 (cluster_natural R hR _ (hLc _)).1).le)
    · dsimp [b]
      field_simp
      norm_num
    · intro j
      exact hest _ (cluster_natural R hR _ (hLc _)) (hLW _).1.2
  refine ⟨L, hLc, hLs, ?_, hne⟩
  intro n
  refine ⟨(hLW n).1.1, ?_⟩
  obtain ⟨Q, _, hQr, hQ⟩ := exists_rank_two_natural_approx (L n)
    (cluster_mem_k4 R hR _ (hLc n)) (by rw [hz]; norm_num)
  have he : L n = Q := by
    rw [hz n, mul_zero] at hQ
    exact dist_eq_zero.mp (le_antisymm hQ dist_nonneg)
  simpa only [he] using hQr

noncomputable def scatterDet (R : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ((H 4 * R).trace ^ 2 - ((H 4 * R) * (H 4 * R)).trace) / 2

lemma scatterDet_continuous : Continuous scatterDet := by
  unfold scatterDet
  fun_prop

lemma rectangular_trace_square {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) :
    ((A * B) * (A * B)).trace = ((B * A) * (B * A)).trace := by
  calc
    _ = ((A * (B * A)) * B).trace := by simp only [Matrix.mul_assoc]
    _ = (B * (A * (B * A))).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

lemma scatterDet_gram (Y : Matrix (Fin 4) (Fin 2) ℝ) :
    scatterDet (Y * Yᵀ) = (Yᵀ * H 4 * Y).det := by
  have htr := Matrix.trace_mul_comm (H 4 * Y) Yᵀ
  have hsq := rectangular_trace_square (H 4 * Y) Yᵀ
  unfold scatterDet
  simp only [← Matrix.mul_assoc] at htr hsq ⊢
  rw [htr, hsq]
  let S := Yᵀ * H 4 * Y
  have hh : (S.trace ^ 2 - (S * S).trace) / 2 = S.det := by
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  simpa only [S, Matrix.mul_assoc] using hh

lemma planar_discriminant (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : Sᵀ = S)
    (x y : Fin 2 → ℝ) :
    (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S *ᵥ y) - (x ⬝ᵥ S *ᵥ y) ^ 2 =
      S.det * ((x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2) := by
  have hs : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two, hs]
  ring

lemma pair_defect_identity (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : NaturalDomain R) (hr : R.rank ≤ 2) (i j : Fin 4) :
    (1 - pearson R i j ^ 2) * (rowLenSq R i * rowLenSq R j) =
      scatterDet R * (1 - R i j ^ 2) := by
  obtain ⟨Y, hY⟩ := FixedPoints.GC4.planar_representation_rank_at_most_two R
    ⟨hR.1, hR.2.1⟩ hr
  let S := Yᵀ * H 4 * Y
  have hH : (H 4)ᵀ = H 4 := by
    ext a b
    simp [H, onesMat, Matrix.one_apply, eq_comm]
  have hS : Sᵀ = S := by simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, hH, Matrix.mul_assoc]
  have he (a b : Fin 4) : (R * H 4 * R) a b = Y a ⬝ᵥ S *ᵥ Y b := by
    rw [hY.1]
    have hm : (Y * Yᵀ) * H 4 * (Y * Yᵀ) = Y * S * Yᵀ := by
      simp only [S, Matrix.mul_assoc]
    rw [hm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  have hy (a b : Fin 4) : Y a ⬝ᵥ Y b = R a b := by rw [hY.1]; rfl
  have hd := planar_discriminant S hS (Y i) (Y j)
  rw [hy, hy, hy, hR.2.1 i, hR.2.1 j, one_mul, ← he, ← he, ← he] at hd
  have hdet : S.det = scatterDet R := by rw [hY.1, scatterDet_gram]
  rw [hdet] at hd
  have hi := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR i
  have hj := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR j
  have hsi : (rowLen R i) ^ 2 = rowLenSq R i :=
    Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp hi))
  have hsj : (rowLen R j) ^ 2 = rowLenSq R j :=
    Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp hj))
  have hp : pearson R i j * (rowLen R i * rowLen R j) = (R * H 4 * R) i j := by
    simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal]
    field_simp
  have hps := congrArg (fun x : ℝ => x ^ 2) hp
  simp only [mul_pow, hsi, hsj] at hps
  change rowLenSq R i * rowLenSq R j - (R * H 4 * R) i j ^ 2 = _ at hd
  nlinarith [hps]

lemma pair_defect_contract (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : NaturalDomain R) (hr : R.rank ≤ 2) (i j : Fin 4)
    (hb : scatterDet R ≤ (3 / 4 : ℝ) * (rowLenSq R i * rowLenSq R j)) :
    1 - pearson R i j ^ 2 ≤ (3 / 4 : ℝ) * (1 - R i j ^ 2) := by
  have hi := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR i
  have hj := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR j
  have hd : 0 < rowLenSq R i * rowLenSq R j :=
    mul_pos (Real.sqrt_pos.mp hi) (Real.sqrt_pos.mp hj)
  have he := pair_defect_identity R hR hr i j
  have hsq := (FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector.psd_entry
    hR.1 (hR.2.1 i) (hR.2.1 j)).1
  have hh := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hsq)
  apply (mul_le_mul_iff_left₀ hd).mp
  nlinarith only [he, hh]

lemma backward_contraction_zero (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, a n ≤ 1) (hs : ∀ n, a n ≤ (3 / 4 : ℝ) * a (n + 1)) : a 0 = 0 := by
  have hi : ∀ n, a 0 ≤ (3 / 4 : ℝ) ^ n * a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        a 0 ≤ (3 / 4 : ℝ) ^ n * a n := ih
        _ ≤ (3 / 4 : ℝ) ^ n * ((3 / 4 : ℝ) * a (n + 1)) :=
          mul_le_mul_of_nonneg_left (hs n) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have hbound : ∀ n, a 0 ≤ (3 / 4 : ℝ) ^ n := by
    intro n
    exact (hi n).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb n)
        (by positivity : 0 ≤ (3 / 4 : ℝ) ^ n))
  exact le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)) hbound) (ha 0)

lemma backward_pair_defect_zero (L : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hL : ∀ n, NaturalDomain (L n)) (hr : ∀ n, (L n).rank ≤ 2)
    (hs : ∀ n, pearson (L (n + 1)) = L n) (i j : Fin 4)
    (hb : ∀ n, scatterDet (L n) ≤ (3 / 4 : ℝ) * (rowLenSq (L n) i * rowLenSq (L n) j)) :
    L 0 i j ^ 2 = 1 := by
  have hz := backward_contraction_zero (fun n => 1 - L n i j ^ 2)
    (fun n => sub_nonneg.mpr (FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector.psd_entry
      (hL n).1 ((hL n).2.1 i) ((hL n).2.1 j)).1)
    (fun n => by nlinarith [sq_nonneg (L n i j)])
    (fun n => by
      simpa only [hs n] using pair_defect_contract (L (n + 1)) (hL _) (hr _) i j (hb _))
  linarith

lemma pair_chart_open (i j : Fin 4) :
    IsOpen {R : Matrix (Fin 4) (Fin 4) ℝ |
      scatterDet R < (3 / 4 : ℝ) * (rowLenSq R i * rowLenSq R j)} := by
  exact isOpen_lt scatterDet_continuous (by
    have hi := FixedPoints.Proofs.GC4.quadratic_transverse_estimate.rowLenSq_continuous i
    have hj := FixedPoints.Proofs.GC4.quadratic_transverse_estimate.rowLenSq_continuous j
    fun_prop)

lemma W_pair_bounds (c : ℝ) :
    scatterDet (FPC.W c) < (3 / 4 : ℝ) * (rowLenSq (FPC.W c) 1 * rowLenSq (FPC.W c) 2) ∧
    scatterDet (FPC.W c) < (3 / 4 : ℝ) * (rowLenSq (FPC.W c) 1 * rowLenSq (FPC.W c) 3) := by
  have hd : scatterDet (FPC.W c) = 2 * (1 - c ^ 2) := by
    norm_num [scatterDet, FPC.W, H, onesMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  have hl (i : Fin 4) (hi : i ≠ 0) : rowLenSq (FPC.W c) i = (3 * c ^ 2 - 2 * c + 11) / 4 := by
    fin_cases i <;> norm_num [rowLenSq, FPC.W, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at * <;> ring
  have hp : 2 < (3 * c ^ 2 - 2 * c + 11) / 4 := by nlinarith [sq_nonneg (3 * c - 1)]
  rw [hd, hl 1 (by decide), hl 2 (by decide), hl 3 (by decide)]
  constructor <;> nlinarith [sq_nonneg c]

lemma Q_pair_bound :
    scatterDet FPC.Q < (3 / 4 : ℝ) * (rowLenSq FPC.Q 0 * rowLenSq FPC.Q 1) := by
  norm_num [scatterDet, rowLenSq, FPC.Q, H, onesMat, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

lemma rank_two_set_spec (S : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hS : S ∈ rankTwoFixedSets) :
    ∀ A ∈ S, A ∈ CFP.CorrelationMatrices 4 ∧ A.rank ≤ 2 := by
  simp only [rankTwoFixedSets, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  intro A hA
  rcases hS with rfl | rfl | rfl
  · have h := (FixedPoints.GC4.other_fixed_points_rank_at_most_two A).2.1 (Or.inl hA)
    exact ⟨⟨h.1.1, h.1.2.1⟩, h.2.2.1.le⟩
  · have h := (FixedPoints.GC4.other_fixed_points_rank_at_most_two A).2.1 (Or.inr hA)
    exact ⟨⟨h.1.1, h.1.2.1⟩, h.2.2.1.le⟩
  · have h := (FixedPoints.GC4.other_fixed_points_rank_at_most_two A).1 hA
    exact ⟨⟨h.1.1, h.1.2.1⟩, h.2.2.le⟩

lemma capture_permutation_orbit (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hcap : ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
      IsLegalOrbit R → A ∈ clusterSet R → ∃ L, Tendsto R atTop (𝓝 L))
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hcl : ∃ L ∈ clusterSet R, L ∈ FPC.Orb A) : ∃ L, Tendsto R atTop (𝓝 L) := by
  obtain ⟨_, hcl, π, rfl⟩ := hcl
  let R' : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun n => (R n).submatrix π.symm π.symm
  have hR' : IsLegalOrbit R' := by
    refine ⟨fun n => FixedPoints.Proofs.GC4.capture_at_q.natural_perm _ (hR.1 n) _, ?_⟩
    intro n
    dsimp [R']
    rw [hR.2 n, FixedPoints.Proofs.GC4.capture_at_q.pearson_perm]
  have hA : A ∈ clusterSet R' := by
    obtain ⟨φ, hφ, hlim⟩ := cluster_subsequence R _ hcl
    apply FixedPoints.Proofs.GC4.capture_at_q.mem_of_subseq hφ
    have hc : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.submatrix π.symm π.symm) :=
      continuous_id.matrix_submatrix _ _
    have hh := (hc.tendsto _).comp hlim
    have he : (A.submatrix π π).submatrix π.symm π.symm = A := by
      ext i j
      simp
    rw [he] at hh
    exact hh
  obtain ⟨L, hL⟩ := hcap R' hR' hA
  refine ⟨L.submatrix π π, ?_⟩
  have hc : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.submatrix π π) :=
    continuous_id.matrix_submatrix _ _
  have hh := (hc.tendsto _).comp hL
  have he : (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.submatrix π π) ∘ R' = R := by
    funext n
    ext i j
    simp [R']
  rw [he] at hh
  exact hh

lemma capture_W_canonical (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hcl : FPC.W FPC.cStar ∈ clusterSet R) :
    ∃ L, Tendsto R atTop (𝓝 L) := by
  by_contra hn
  let B := FPC.W FPC.cStar
  let W : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    {M | scatterDet M < (3 / 4 : ℝ) * (rowLenSq M 1 * rowLenSq M 2)} ∩
    {M | scatterDet M < (3 / 4 : ℝ) * (rowLenSq M 1 * rowLenSq M 3)}
  have hW : IsOpen W := (pair_chart_open 1 2).inter (pair_chart_open 1 3)
  have hB : B ∈ FPC.Orb B := ⟨Equiv.refl _, rfl⟩
  have hBi : B ∈ isolatedFixedPoints := by
    change B ∈ FPC.Orb FPC.Q ∪ FPC.Orb B ∪ FPC.Orb FPC.V ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.T
    exact Or.inl (Or.inl (Or.inl (Or.inr hB)))
  have hS : FPC.Orb B ∈ rankTwoFixedSets := by simp [rankTwoFixedSets, B]
  obtain ⟨L, hLc, hLs, hLW, hne⟩ := rank_two_first_exit R hR hn {B} (FPC.Orb B)
    (Or.inr ⟨B, hBi, rfl⟩) (Set.singleton_subset_iff.mpr hB) hS
    (rank_two_set_spec _ hS) ⟨B, hcl, rfl⟩ W hW
    (Set.singleton_subset_iff.mpr (W_pair_bounds FPC.cStar))
  have hnat : ∀ n, NaturalDomain (L n) := fun n => cluster_natural R hR _ (hLc n)
  have h12 := backward_pair_defect_zero L hnat (fun n => (hLW n).2) hLs 1 2
    (fun n => (hLW n).1.1.le)
  have h13 := backward_pair_defect_zero L hnat (fun n => (hLW n).2) hLs 1 3
    (fun n => (hLW n).1.2.le)
  obtain ⟨Y, hY⟩ := FixedPoints.GC4.planar_representation_rank_at_most_two (L 0)
    ⟨(hnat 0).1, (hnat 0).2.1⟩ (hLW 0).2
  have hYn : ∀ i, Y i ≠ 0 := by
    intro i hi
    have hu := hY.2 i
    change ∑ j, (Y i) j ^ 2 = 1 at hu
    simp [hi] at hu
  apply hne
  apply two_line_cluster_fixed R hR hn (L 0) (hLc 0) Y hY
    (Submodule.span ℝ {Y 0}) (Submodule.span ℝ {Y 1})
    (finrank_span_singleton (hYn 0)) (finrank_span_singleton (hYn 1))
  intro i
  fin_cases i
  · exact Or.inl (Submodule.subset_span (Set.mem_singleton _))
  · exact Or.inr (Submodule.subset_span (Set.mem_singleton _))
  · apply Or.inr
    apply FixedPoints.Proofs.GC4.convergence_rank_at_most_two.gram_line_of_corr_square _ Y hY 2 1
    have he : L 0 2 1 = L 0 1 2 := by simpa using (hnat 0).1.1.apply 1 2
    simpa [he] using h12
  · apply Or.inr
    apply FixedPoints.Proofs.GC4.convergence_rank_at_most_two.gram_line_of_corr_square _ Y hY 3 1
    have he : L 0 3 1 = L 0 1 3 := by simpa using (hnat 0).1.1.apply 1 3
    simpa [he] using h13

lemma capture_W (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hcl : ∃ L ∈ clusterSet R, L ∈ FPC.Orb (FPC.W FPC.cStar)) :
    ∃ L, Tendsto R atTop (𝓝 L) :=
  capture_permutation_orbit _ capture_W_canonical R hR hcl

lemma antipodal_form_of_entry (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : NaturalDomain M) (h01 : M 0 1 = -1) :
    M = antipodalForm (M 0 2) (M 0 3) (M 2 3) := by
  have hcol := (FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector.psd_entry
    hM.1 (hM.2.1 0) (hM.2.1 1)).2 (by rw [h01]; norm_num)
  have hsym : ∀ i j, M j i = M i j := by intro i j; simpa using hM.1.1.apply i j
  apply FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector.af_of_anti M (Equiv.refl _)
    hsym hM.2.1
  intro l
  simpa only [Equiv.refl_apply, hsym, h01, neg_mul, one_mul] using hcol l

lemma antipodal_form_orbit (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : NaturalDomain M) (h01 : M 0 1 = -1) :
    ∀ n, (@pearson 4)^[n] M = antipodalForm (((@pearson 4)^[n] M) 0 2)
      (((@pearson 4)^[n] M) 0 3) (((@pearson 4)^[n] M) 2 3) := by
  have hcol := (FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector.psd_entry
    hM.1 (hM.2.1 0) (hM.2.1 1)).2 (by rw [h01]; norm_num)
  have hsym : ∀ i j, M j i = M i j := by intro i j; simpa using hM.1.1.apply i j
  have hrows : ∀ n,
      (∀ l, ((@pearson 4)^[n] M) 1 l = -1 * ((@pearson 4)^[n] M) 0 l) ∧
      (∀ l, ((@pearson 4)^[n] M) l 1 = -1 * ((@pearson 4)^[n] M) l 0) := by
    intro n
    induction n with
    | zero => exact ⟨fun l => by simpa only [Function.iterate_zero_apply, hsym, h01] using hcol l,
        fun l => by simpa only [Function.iterate_zero_apply, h01] using hcol l⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector.pearson_row
        _ (-1) (by norm_num) 0 1 ih.1 ih.2
  intro n
  apply antipodal_form_of_entry _ ((iterate_legal M hM).1 n)
  change ((@pearson 4)^[n] M) 0 1 = -1
  rw [(hrows n).2]
  have hd := ((iterate_legal M hM).1 n).2.1 0
  change ((@pearson 4)^[n] M) 0 0 = 1 at hd
  rw [hd]
  norm_num

lemma antipodal_orbit_sector (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : NaturalDomain M) (h01 : M 0 1 = -1) :
    ∀ n, (@pearson 4)^[n] M ∈ antipodalSector := by
  intro n
  have hn := (iterate_legal M hM).1 n
  refine ⟨⟨hn.1, hn.2.1⟩, ((@pearson 4)^[n] M) 0 2,
    ((@pearson 4)^[n] M) 0 3, ((@pearson 4)^[n] M) 2 3, Equiv.refl _, ?_⟩
  exact antipodal_form_orbit M hM h01 n

lemma axis_rank_two_fixed (c : ℝ) (hr : (antipodalForm 0 0 c).rank ≤ 2) :
    pearson (antipodalForm 0 0 c) = antipodalForm 0 0 c := by
  have hd : ((antipodalForm 0 0 c).submatrix (![0,2,3] : Fin 3 → Fin 4)
      (![0,2,3] : Fin 3 → Fin 4)).det = 0 := by
    by_contra hn
    have hh := Matrix.rank_of_det_ne_zero hn
    have hb := Matrix.rank_submatrix_le (antipodalForm 0 0 c)
      (![0,2,3] : Fin 3 → Fin 4) (![0,2,3] : Fin 3 → Fin 4)
    simp only [Fintype.card_fin] at hh
    omega
  norm_num [Matrix.det_fin_three, Matrix.submatrix, antipodalForm] at hd
  have hc : c = 1 ∨ c = -1 := by apply sq_eq_one_iff.mp; nlinarith [hd]
  rw [FixedPoints.Proofs.GC4.convergence_antipodal_sector.axis_update]
  congr 1
  rcases hc with rfl | rfl <;>
    norm_num [FixedPoints.Proofs.GC4.convergence_antipodal_sector.axisf,
      FixedPoints.Proofs.GC4.convergence_antipodal_sector.quad]

lemma nonfixed_rank_two_antipodal_forces_convergence
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hMc : M ∈ clusterSet R)
    (hr : M.rank ≤ 2) (h01 : M 0 1 = -1) (hne : pearson M ≠ M) :
    ∃ L, Tendsto R atTop (𝓝 L) := by
  have hM := cluster_natural R hR M hMc
  have hform := antipodal_form_of_entry M hM h01
  have hp : 0 < antipodalMax (M 0 2) (M 0 3) := by
    by_contra hh
    have hz : antipodalMax (M 0 2) (M 0 3) = 0 :=
      le_antisymm (le_of_not_gt hh) (le_max_of_le_left (abs_nonneg _))
    have ha : M 0 2 = 0 := abs_eq_zero.mp (le_antisymm
      ((le_max_left _ _).trans hz.le) (abs_nonneg _))
    have hb : M 0 3 = 0 := abs_eq_zero.mp (le_antisymm
      ((le_max_right _ _).trans hz.le) (abs_nonneg _))
    rw [ha, hb] at hform
    exact hne (by rw [hform]; exact axis_rank_two_fixed _ (hform ▸ hr))
  obtain ⟨_, L, hlim, htype⟩ := FixedPoints.GC4.limits_antipodal_sector_when_m_positive
    (fun n => (@pearson 4)^[n] M) (fun n => ((@pearson 4)^[n] M) 0 2)
    (fun n => ((@pearson 4)^[n] M) 0 3) (fun n => ((@pearson 4)^[n] M) 2 3)
    (iterate_legal M hM) (antipodal_orbit_sector M hM h01)
    (fun n => ⟨Equiv.refl _, antipodal_form_orbit M hM h01 n⟩) hp
  have hLc := iterate_limit_cluster R hR M L hMc hlim
  rcases htype with hw | hs
  · exact capture_W R hR ⟨L, hLc, hw⟩
  · exact ⟨L, FixedPoints.Proofs.GC4.boundary_principle.sign_cluster_converges R hR L hs hLc⟩

lemma capture_Q_canonical (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hcl : FPC.Q ∈ clusterSet R) :
    ∃ L, Tendsto R atTop (𝓝 L) := by
  by_contra hn
  let W : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    {M | scatterDet M < (3 / 4 : ℝ) * (rowLenSq M 0 * rowLenSq M 1)} ∩
    {M | M 0 1 < 0}
  have hW : IsOpen W := (pair_chart_open 0 1).inter (isOpen_lt (by fun_prop) continuous_const)
  have hQ : FPC.Q ∈ FPC.Orb FPC.Q := ⟨Equiv.refl _, rfl⟩
  have hQi : FPC.Q ∈ isolatedFixedPoints :=
    Or.inl (Or.inl (Or.inl (Or.inl hQ)))
  have hS : FPC.Orb FPC.Q ∈ rankTwoFixedSets := by simp [rankTwoFixedSets]
  obtain ⟨L, hLc, hLs, hLW, hne⟩ := rank_two_first_exit R hR hn {FPC.Q} (FPC.Orb FPC.Q)
    (Or.inr ⟨FPC.Q, hQi, rfl⟩) (Set.singleton_subset_iff.mpr hQ) hS
    (rank_two_set_spec _ hS) ⟨FPC.Q, hcl, rfl⟩ W hW
    (Set.singleton_subset_iff.mpr ⟨Q_pair_bound, by norm_num [FPC.Q]⟩)
  have hnat : ∀ n, NaturalDomain (L n) := fun n => cluster_natural R hR _ (hLc n)
  have h01 := backward_pair_defect_zero L hnat (fun n => (hLW n).2) hLs 0 1
    (fun n => (hLW n).1.1.le)
  have he : L 0 0 1 = -1 := by
    have hneg : L 0 0 1 < 0 := (hLW 0).1.2
    rcases sq_eq_one_iff.mp h01 with hp | hm
    · linarith
    · exact hm
  exact hn (nonfixed_rank_two_antipodal_forces_convergence R hR (L 0) (hLc 0) (hLW 0).2 he hne)

lemma capture_Q (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hcl : ∃ L ∈ clusterSet R, L ∈ FPC.Orb FPC.Q) : ∃ L, Tendsto R atTop (𝓝 L) :=
  capture_permutation_orbit _ capture_Q_canonical R hR hcl

lemma low_rank_fixed_type (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : M ∈ FixedPointSet 4) (hr : M.rank ≤ 2) :
    M ∈ FPC.A ∨ M ∈ SignFixed ∨ M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) := by
  have hc := (FixedPoints.FPC.complete_four_dimensional_fixed_point_classification
    (by norm_num) coupled_root_unique SignFixed rfl).1
  rw [hc] at hf
  rcases hf with ((((((hA | hs) | hQ) | hW) | hT) | hU) | hV)
  · exact Or.inl hA
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr (Or.inl hQ))
  · exact Or.inr (Or.inr (Or.inr hW))
  · have ht := (FixedPoints.FPC.tetrahedral_fixed_point (by norm_num)).2.2.2.1
    have he : M = FPC.T := hT
    change FPC.T.rank = 3 at ht
    rw [he, ht] at hr
    omega
  · have ht := ((FixedPoints.FPC.four_triangle_orthogonal_point_fixed_points (by norm_num)).2 M hU).1
    omega
  · have ht := ((FixedPoints.FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).2 M hV).2.2.1
    omega

lemma low_rank_forward_limit (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : NaturalDomain M) (hr : M.rank ≤ 2) :
    ∃ L, L ∈ FixedPointSet 4 ∧ L.rank ≤ 2 ∧ Tendsto (fun n => (@pearson 4)^[n] M) atTop (𝓝 L) := by
  have hn := iterate_legal M hM
  have hrn := iterate_rank_le_two M hM hr
  obtain ⟨L, hLf, hlim⟩ := FixedPoints.Proofs.GC4.convergence_rank_at_most_two.solution_weak _ hn hrn
  refine ⟨L, hLf, ?_, hlim⟩
  have hclosed := (FixedPoints.GC4.rank_cluster_set _ hn).2.2.1.isClosed_preimage 2
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall hrn)

lemma nonfixed_low_rank_cluster_converges
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hMc : M ∈ clusterSet R)
    (hr : M.rank ≤ 2) (hne : pearson M ≠ M) : ∃ L, Tendsto R atTop (𝓝 L) := by
  have hM := cluster_natural R hR M hMc
  obtain ⟨L, hLf, hLr, hlim⟩ := low_rank_forward_limit M hM hr
  have hLc := iterate_limit_cluster R hR M L hMc hlim
  rcases low_rank_fixed_type L hLf hLr with hA | hs | hQ | hW
  · have hf := FixedPoints.GC4.no_nonstationary_return_c _ L
      (iterate_legal M hM) (iterate_rank_le_two M hM hr) hlim hA
    exact (hne ((fixed_set_iff M).mp hf).2).elim
  · exact ⟨L, FixedPoints.Proofs.GC4.boundary_principle.sign_cluster_converges R hR L hs hLc⟩
  · exact capture_Q R hR ⟨L, hLc, hQ⟩
  · exact capture_W R hR ⟨L, hLc, hW⟩

lemma capture_family (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hcl : ∃ L ∈ clusterSet R, L ∈ FPC.A) : ∃ L, Tendsto R atTop (𝓝 L) := by
  by_contra hn
  have hS : FPC.A ∈ rankTwoFixedSets := by simp [rankTwoFixedSets]
  obtain ⟨L, hLc, _, hLr, hne⟩ := rank_two_first_exit R hR hn FPC.A FPC.A
    (Or.inl rfl) Set.Subset.rfl hS (rank_two_set_spec _ hS) hcl Set.univ isOpen_univ
    (Set.subset_univ _)
  exact hn (nonfixed_low_rank_cluster_converges R hR (L 0) (hLc 0) (hLr 0).2 hne)

lemma capture_low_rank (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hcl : ∃ L ∈ clusterSet R, L.rank ≤ 2) : ∃ L, Tendsto R atTop (𝓝 L) := by
  obtain ⟨M, hMc, hr⟩ := hcl
  have hM := cluster_natural R hR M hMc
  obtain ⟨L, hLf, hLr, hlim⟩ := low_rank_forward_limit M hM hr
  have hLc := iterate_limit_cluster R hR M L hMc hlim
  rcases low_rank_fixed_type L hLf hLr with hA | hs | hQ | hW
  · exact capture_family R hR ⟨L, hLc, hA⟩
  · exact ⟨L, FixedPoints.Proofs.GC4.boundary_principle.sign_cluster_converges R hR L hs hLc⟩
  · exact capture_Q R hR ⟨L, hLc, hQ⟩
  · exact capture_W R hR ⟨L, hLc, hW⟩

noncomputable def normalizedKernel (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ :=
  fun i => M.adjugate i 0 / M.adjugate 0 0

lemma normalizedKernel_zero (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h0 : M.adjugate 0 0 ≠ 0) : normalizedKernel M 0 = 1 := by
  exact div_self h0

lemma normalizedKernel_kernel (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hr : M.rank ≤ 3) : M *ᵥ normalizedKernel M = 0 := by
  have hd : M.det = 0 := by
    by_contra hn
    have h := Matrix.rank_of_det_ne_zero hn
    simp only [Fintype.card_fin] at h
    omega
  have he : normalizedKernel M = (M.adjugate 0 0)⁻¹ • M.adjugate.col 0 := by
    ext i
    simp [normalizedKernel, div_eq_mul_inv, mul_comm]
  rw [he, Matrix.mulVec_smul]
  have hz : M *ᵥ M.adjugate.col 0 = 0 := by
    have hh := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℝ => N.col 0) (Matrix.mul_adjugate M)
    have hz0 : (0 : Matrix (Fin 4) (Fin 4) ℝ).col 0 = (0 : Fin 4 → ℝ) := by
      ext i
      rfl
    simpa only [hd, zero_smul, Matrix.col_mul_eq_mulVec_col, hz0] using hh
  rw [hz, smul_zero]

lemma normalizedKernel_transport (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : NaturalDomain M) (hr : M.rank = 3) (hr' : (pearson M).rank = 3)
    (h0 : M.adjugate 0 0 ≠ 0) (h0' : (pearson M).adjugate 0 0 ≠ 0) (i : Fin 4) :
    normalizedKernel (pearson M) i =
      (rowLen M i / rowLen M 0) * normalizedKernel M i := by
  have hz := normalizedKernel_zero M h0
  have hz' := normalizedKernel_zero (pearson M) h0'
  have hn' : normalizedKernel (pearson M) ≠ 0 := by
    intro he
    have hh := congrFun he 0
    rw [hz'] at hh
    norm_num at hh
  have hk' := FixedPoints.Proofs.GC4.capture_at_q.ker_eq_span (pearson M) hr'
    (normalizedKernel (pearson M)) hn' (normalizedKernel_kernel _ hr'.le)
  have ht := FixedPoints.Proofs.GC4.capture_at_q.pearson_kernel M hM
    (normalizedKernel M) (normalizedKernel_kernel _ hr.le)
  have hmem : diagonal (rowLen M) *ᵥ normalizedKernel M ∈
      Submodule.span ℝ {normalizedKernel (pearson M)} := by
    rw [← hk']
    exact ht
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc0 := congrFun hc 0
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hz, hz', mul_one] at hc0
  have hci := congrFun hc i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hc0] at hci
  have hp := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) M hM 0
  calc
    normalizedKernel (pearson M) i = rowLen M i * normalizedKernel M i / rowLen M 0 :=
      (eq_div_iff hp.ne').mpr (by nlinarith only [hci])
    _ = _ := by ring

lemma V_kernel_entries : ∀ i : Fin 4,
    FPC.V.adjugate i 0 = (![8 / 9, 8 / 9, 0, 0] : Fin 4 → ℝ) i := by
  intro i
  fin_cases i <;>
    norm_num [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three,
      Matrix.submatrix, FPC.V, Fin.succAbove]

lemma V_length_bounds :
    rowLenSq FPC.V 2 < (9 / 16 : ℝ) * rowLenSq FPC.V 0 ∧
    rowLenSq FPC.V 3 < (9 / 16 : ℝ) * rowLenSq FPC.V 0 := by
  norm_num [rowLenSq, FPC.V, H, onesMat, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_four]

lemma capture_V_canonical (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hcl : FPC.V ∈ clusterSet R) :
    ∃ L, Tendsto R atTop (𝓝 L) := by
  by_contra hn
  have hrank : ∀ M ∈ clusterSet R, M.rank = 3 := by
    intro M hM
    have hle := (FixedPoints.GC4.properties_cluster_set R hR).2.2.2 M hM
    have hnot : ¬ M.rank ≤ 2 := fun hh => hn (capture_low_rank R hR ⟨M, hM, hh⟩)
    omega
  let W : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    {M | 0 < M.adjugate 0 0 ∧ 0 < M.adjugate 1 0 ∧
      |M.adjugate 2 0| < M.adjugate 0 0 ∧ |M.adjugate 3 0| < M.adjugate 0 0 ∧
      rowLenSq M 2 < (9 / 16 : ℝ) * rowLenSq M 0 ∧
      rowLenSq M 3 < (9 / 16 : ℝ) * rowLenSq M 0}
  have hW : IsOpen W := by
    have ha (i : Fin 4) : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.adjugate i 0) := by fun_prop
    have hl (i : Fin 4) := FixedPoints.Proofs.GC4.quadratic_transverse_estimate.rowLenSq_continuous i
    exact (isOpen_lt continuous_const (ha 0)).inter
      ((isOpen_lt continuous_const (ha 1)).inter
      ((isOpen_lt (ha 2).abs (ha 0)).inter
      ((isOpen_lt (ha 3).abs (ha 0)).inter
      ((isOpen_lt (hl 2) ((hl 0).const_mul _)).inter
        (isOpen_lt (hl 3) ((hl 0).const_mul _))))))
  have hVW : FPC.V ∈ W := by
    change 0 < FPC.V.adjugate 0 0 ∧ 0 < FPC.V.adjugate 1 0 ∧
      |FPC.V.adjugate 2 0| < FPC.V.adjugate 0 0 ∧
      |FPC.V.adjugate 3 0| < FPC.V.adjugate 0 0 ∧ _
    rw [V_kernel_entries, V_kernel_entries, V_kernel_entries, V_kernel_entries]
    norm_num only [Matrix.cons_val, abs_zero, and_self, true_and]
    exact V_length_bounds
  have hVi : FPC.V ∈ isolatedFixedPoints :=
    Or.inl (Or.inl (Or.inr ⟨Equiv.refl _, rfl⟩))
  obtain ⟨L, hLc, hLs, hLW, hne⟩ := first_exit_in_chart R hR hn {FPC.V}
    (Or.inr ⟨FPC.V, hVi, rfl⟩) ⟨FPC.V, hcl, rfl⟩ W hW
    (Set.singleton_subset_iff.mpr hVW)
  have hnat : ∀ n, NaturalDomain (L n) := fun n => cluster_natural R hR _ (hLc n)
  have h0 : ∀ n, (L n).adjugate 0 0 ≠ 0 := fun n => (hLW n).1.ne'
  have htail : ∀ i : Fin 4, (i = 2 ∨ i = 3) → normalizedKernel (L 0) i = 0 := by
    intro i hi
    have hb : ∀ n, |normalizedKernel (L n) i| ≤ 1 := by
      intro n
      have hh : |(L n).adjugate i 0| < (L n).adjugate 0 0 := by
        rcases hi with rfl | rfl
        · exact (hLW n).2.2.1
        · exact (hLW n).2.2.2.1
      change |(L n).adjugate i 0 / (L n).adjugate 0 0| ≤ 1
      rw [abs_div, abs_of_pos (hLW n).1]
      exact (div_le_one (hLW n).1).mpr hh.le
    have hs : ∀ n, |normalizedKernel (L n) i| ≤ (3 / 4 : ℝ) * |normalizedKernel (L (n + 1)) i| := by
      intro n
      have hF0 : (pearson (L (n + 1))).adjugate 0 0 ≠ 0 := by rw [hLs]; exact h0 n
      have hFr : (pearson (L (n + 1))).rank = 3 := by rw [hLs]; exact hrank _ (hLc n)
      have ht := normalizedKernel_transport (L (n + 1)) (hnat _) (hrank _ (hLc _)) hFr
        (h0 _) hF0 i
      rw [hLs] at ht
      rw [ht, abs_mul]
      have hd0 := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) _ (hnat (n + 1)) 0
      have hdi := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) _ (hnat (n + 1)) i
      rw [abs_of_pos (div_pos hdi hd0)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply (div_le_iff₀ hd0).mpr
      have hh : rowLenSq (L (n + 1)) i < (9 / 16 : ℝ) * rowLenSq (L (n + 1)) 0 := by
        rcases hi with rfl | rfl
        · exact (hLW (n + 1)).2.2.2.2.1
        · exact (hLW (n + 1)).2.2.2.2.2
      have hsq0 : rowLen (L (n + 1)) 0 ^ 2 = rowLenSq (L (n + 1)) 0 :=
        Real.sq_sqrt (Real.sqrt_pos.mp hd0).le
      have hsqi : rowLen (L (n + 1)) i ^ 2 = rowLenSq (L (n + 1)) i :=
        Real.sq_sqrt (Real.sqrt_pos.mp hdi).le
      nlinarith [sq_nonneg (rowLen (L (n + 1)) i - (3 / 4 : ℝ) * rowLen (L (n + 1)) 0)]
    exact abs_eq_zero.mp (backward_contraction_zero
      (fun n => |normalizedKernel (L n) i|) (fun _ => abs_nonneg _) hb hs)
  have hw0 := normalizedKernel_zero (L 0) (h0 0)
  have hw2 := htail 2 (Or.inl rfl)
  have hw3 := htail 3 (Or.inr rfl)
  have hw1 : 0 < normalizedKernel (L 0) 1 := div_pos (hLW 0).2.1 (hLW 0).1
  have hk := normalizedKernel_kernel (L 0) (hrank _ (hLc 0)).le
  have hk0 := congrFun hk 0
  have hk1 := congrFun hk 1
  have hsym : L 0 1 0 = L 0 0 1 := by simpa using (hnat 0).1.1.apply 0 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hw0, hw2, hw3,
    (hnat 0).2.1, mul_zero, mul_one, one_mul, add_zero, Pi.zero_apply, hsym] at hk0 hk1
  have h01 : L 0 0 1 = -1 := by nlinarith
  have ho := iterate_legal (L 0) (hnat 0)
  have hsec := antipodal_orbit_sector (L 0) (hnat 0) h01
  obtain ⟨A, hlim⟩ := FixedPoints.Proofs.GC4.convergence_antipodal_sector.solution_weak _ ho hsec
  have hAc := iterate_limit_cluster R hR (L 0) A (hLc 0) hlim
  have hAr := hrank A hAc
  obtain ⟨P, _, hP⟩ := (FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector.solution_weak _ ho hsec).mp
    ⟨A, hlim, hAr⟩
  have hP0 := hP 0
  have hP1 := hP 1
  exact hne (hP1.trans hP0.symm)

lemma capture_V (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hcl : ∃ L ∈ clusterSet R, L ∈ FPC.Orb FPC.V) : ∃ L, Tendsto R atTop (𝓝 L) :=
  capture_permutation_orbit _ capture_V_canonical R hR hcl


theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  ((∃ L ∈ GC4.clusterSet R, L.rank ≤ 2) ∨
    (∃ L ∈ GC4.clusterSet R, L ∈ FPC.Orb FPC.V)) →
  ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  intro R hR hcluster
  rcases hcluster with hlow | hV
  · exact capture_low_rank R hR hlow
  · exact capture_V R hR hV

end FixedPoints.Proofs.GC4.capture_lower_rank_cluster_points
