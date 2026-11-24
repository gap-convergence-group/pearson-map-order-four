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
import FixedPoints.Cards.GC4.kernel_support_signs_persist
import FixedPoints.Cards.GC4.rank_transition
import FixedPoints.Cards.GC4.rank_cluster_set
import FixedPoints.Cards.GC4.cluster_set_forward_invariant
import FixedPoints.Cards.GC4.finite_sets_cluster_points
import FixedPoints.Cards.GC4.f_takes_values_k4
import FixedPoints.Cards.GC4.k4_compact_invariant
import FixedPoints.Cards.GC4.mu_tends_zero_along_orbits
import FixedPoints.Cards.GC4.condition_number_diverges
import FixedPoints.Cards.GC4.condition_number_does_not_decrease
import FixedPoints.Cards.GC4.scalar_metric_gives_t
import FixedPoints.Cards.GC4.representation_over_regular_simplex
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.FPC.zero_exact_residuals_rational_representatives
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.capture_at_q

open Matrix Filter Topology

local instance instFCMat : FirstCountableTopology (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 4 → ℝ))

lemma mem_clusterSet_iff (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (x : Matrix (Fin 4) (Fin 4) ℝ) :
    x ∈ clusterSet R ↔ MapClusterPt x atTop R := by
  simp only [clusterSet, Set.mem_iInter]
  exact mapClusterPt_atTop_iff_forall_mem_closure.symm

lemma subseq_of_mem {R : ℕ → Matrix (Fin 4) (Fin 4) ℝ} {x : Matrix (Fin 4) (Fin 4) ℝ}
    (hx : x ∈ clusterSet R) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (R ∘ ψ) atTop (𝓝 x) :=
  MapClusterPt.tendsto_subseq ((mem_clusterSet_iff R x).mp hx)

lemma mem_of_subseq {R : ℕ → Matrix (Fin 4) (Fin 4) ℝ} {x : Matrix (Fin 4) (Fin 4) ℝ}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hlim : Tendsto (R ∘ ψ) atTop (𝓝 x)) :
    x ∈ clusterSet R := by
  simp only [clusterSet, Set.mem_iInter]
  intro N
  apply mem_closure_of_tendsto hlim
  filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
  exact ⟨ψ j, hj, rfl⟩

lemma ker_eq_span (x : Matrix (Fin 4) (Fin 4) ℝ) (hr : x.rank = 3) (u : Fin 4 → ℝ)
    (hu : u ≠ 0) (hxu : x *ᵥ u = 0) :
    LinearMap.ker x.mulVecLin = Submodule.span ℝ {u} := by
  have h := LinearMap.finrank_range_add_finrank_ker x.mulVecLin
  change x.rank + Module.finrank ℝ (LinearMap.ker x.mulVecLin) = _ at h
  rw [hr] at h
  simp at h
  have hle : Submodule.span ℝ {u} ≤ LinearMap.ker x.mulVecLin := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hxu
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [finrank_span_singleton hu]
  omega

lemma exists_ker (x : Matrix (Fin 4) (Fin 4) ℝ) (hr : x.rank = 3) :
    ∃ u : Fin 4 → ℝ, u ≠ 0 ∧ x *ᵥ u = 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker x.mulVecLin
  change x.rank + Module.finrank ℝ (LinearMap.ker x.mulVecLin) = _ at h
  rw [hr] at h
  simp at h
  have hne : LinearMap.ker x.mulVecLin ≠ ⊥ := by
    intro hb
    rw [hb] at h
    simp at h
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨u, hu0, hu⟩

lemma minor_zero (x : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) (hu : u ≠ 0)
    (hxu : x *ᵥ u = 0) (j : Fin 4) (huj : u j = 0) :
    (x.submatrix j.succAbove j.succAbove).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨u ∘ j.succAbove, ?_, ?_⟩
  · intro h
    apply hu
    ext k
    rcases Fin.eq_self_or_eq_succAbove j k with hk | ⟨m, hm⟩
    · subst hk; simpa using huj
    · subst hm; simpa using congrFun h m
  · ext m
    have h := congrFun hxu (j.succAbove m)
    simp only [mulVec, dotProduct, Pi.zero_apply] at h ⊢
    rw [Fin.sum_univ_succAbove _ j, huj, mul_zero, zero_add] at h
    simpa [Matrix.submatrix_apply] using h

lemma V_cont : Continuous supportThreeVolume := by
  unfold supportThreeVolume
  exact (Real.continuous_rpow_const (by norm_num)).comp
    (continuous_finsetProd _ (fun i _ => (continuous_id.matrix_submatrix _ _).matrix_det))

lemma V_zero_of_minor (x : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 3)
    (h : (x.submatrix i.castSucc.succAbove i.castSucc.succAbove).det = 0) :
    supportThreeVolume x = 0 := by
  unfold supportThreeVolume
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h]
  exact Real.zero_rpow (by norm_num)

lemma V_rank_le_two (x : Matrix (Fin 4) (Fin 4) ℝ) (h : x.rank ≤ 2) :
    supportThreeVolume x = 0 := by
  apply V_zero_of_minor x 0
  by_contra hne
  have h1 := Matrix.rank_of_det_ne_zero hne
  have h2 := Matrix.rank_submatrix_le x (Fin.succAbove ((0 : Fin 3).castSucc))
    (Fin.succAbove ((0 : Fin 3).castSucc))
  rw [h1] at h2
  simp at h2
  omega

lemma pearson_kernel (x : Matrix (Fin 4) (Fin 4) ℝ) (hx : NaturalDomain x)
    (u : Fin 4 → ℝ) (hxu : x *ᵥ u = 0) :
    pearson x *ᵥ (diagonal (rowLen x) *ᵥ u) = 0 := by
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) x hx
  have hdd : diagonal (fun i => (rowLen x i)⁻¹) * diagonal (rowLen x) = 1 := by
    rw [diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    ext i
    exact inv_mul_cancel₀ (hd i).ne'
  unfold pearson
  rw [mulVec_mulVec, Matrix.mul_assoc, hdd, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec,
    hxu, mulVec_zero, mulVec_zero]

lemma rank_pearson_le (x : Matrix (Fin 4) (Fin 4) ℝ) (hx : NaturalDomain x) :
    (pearson x).rank ≤ x.rank := by
  have h := FixedPoints.GC4.rank_transition x hx
  split_ifs at h <;> omega

lemma limit_kernel (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (v : ℕ → Fin 4 → ℝ) (w : Fin 4 → ℝ)
    (hw : w ≠ 0)
    (hker : ∀ n, R n *ᵥ v n = 0)
    (hsign : ∀ n i, (0 < v n i ↔ 0 < w i) ∧ (v n i < 0 ↔ w i < 0))
    {ψ : ℕ → ℕ} {x : Matrix (Fin 4) (Fin 4) ℝ}
    (hlim : Tendsto (R ∘ ψ) atTop (𝓝 x)) :
    ∃ (u : Fin 4 → ℝ) (χ : ℕ → ℕ), StrictMono χ ∧ ‖u‖ = 1 ∧ x *ᵥ u = 0 ∧
      (∀ i, 0 < w i → 0 ≤ u i) ∧ (∀ i, w i < 0 → u i ≤ 0) ∧ (∀ i, w i = 0 → u i = 0) ∧
      Tendsto (fun j => ‖v (ψ (χ j))‖⁻¹ • v (ψ (χ j))) atTop (𝓝 u) := by
  have hvne : ∀ n, v n ≠ 0 := by
    intro n h
    apply hw
    ext i
    have h1 := hsign n i
    rw [h] at h1
    simp only [Pi.zero_apply, lt_self_iff_false, false_iff, not_lt] at h1
    simp only [Pi.zero_apply]
    linarith [h1.1, h1.2]
  set vh : ℕ → Fin 4 → ℝ := fun n => ‖v n‖⁻¹ • v n with hvh_def
  have hvh : ∀ n, vh n ∈ Metric.sphere (0 : Fin 4 → ℝ) 1 := by
    intro n
    have hn : ‖v n‖ ≠ 0 := norm_ne_zero_iff.mpr (hvne n)
    simp [vh, norm_smul, hn]
  obtain ⟨u, hu, χ, hχ, hlimu⟩ :=
    (isCompact_sphere (0 : Fin 4 → ℝ) 1).tendsto_subseq (fun j => hvh (ψ j))
  have hlimu' : Tendsto (fun j => vh (ψ (χ j))) atTop (𝓝 u) := hlimu
  have hcoord : ∀ i, Tendsto (fun j => vh (ψ (χ j)) i) atTop (𝓝 (u i)) := fun i =>
    ((continuous_apply i).tendsto u).comp hlimu'
  have hvh_i : ∀ n i, vh n i = ‖v n‖⁻¹ * v n i := fun n i => rfl
  have hnpos : ∀ n, 0 < ‖v n‖⁻¹ := fun n => inv_pos.mpr (norm_pos_iff.mpr (hvne n))
  refine ⟨u, χ, hχ, by simpa using hu, ?_, ?_, ?_, ?_, hlimu'⟩
  · have h1 : Tendsto (fun j => R (ψ (χ j)) *ᵥ vh (ψ (χ j))) atTop (𝓝 (x *ᵥ u)) := by
      have hc : Continuous (fun p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) => p.1 *ᵥ p.2) :=
        continuous_fst.matrix_mulVec continuous_snd
      exact (hc.tendsto (x, u)).comp ((hlim.comp hχ.tendsto_atTop).prodMk_nhds hlimu')
    have h2 : ∀ j, R (ψ (χ j)) *ᵥ vh (ψ (χ j)) = 0 := by
      intro j
      simp [vh, mulVec_smul, hker]
    simp_rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  · intro i hi
    apply ge_of_tendsto' (hcoord i)
    intro j
    rw [hvh_i]
    exact (mul_pos (hnpos _) ((hsign _ i).1.mpr hi)).le
  · intro i hi
    apply le_of_tendsto' (hcoord i)
    intro j
    rw [hvh_i]
    exact (mul_neg_of_pos_of_neg (hnpos _) ((hsign _ i).2.mpr hi)).le
  · intro i hi
    have h0 : ∀ j, vh (ψ (χ j)) i = 0 := by
      intro j
      rw [hvh_i]
      have h1 := hsign (ψ (χ j)) i
      rw [hi] at h1
      simp only [lt_self_iff_false, iff_false, not_lt] at h1
      have : v (ψ (χ j)) i = 0 := le_antisymm h1.1 h1.2
      rw [this, mul_zero]
    have hc := hcoord i
    simp_rw [h0] at hc
    exact (tendsto_nhds_unique tendsto_const_nhds hc).symm

lemma lyapunov_const (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (F : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (V : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (K : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hK : IsCompact K) (hRK : ∀ n, R n ∈ K) (hV : Continuous V)
    (hF : ∀ (k : ℕ → ℕ) (L : Matrix (Fin 4) (Fin 4) ℝ), StrictMono k →
      Tendsto (fun j => R (k j)) atTop (𝓝 L) → Tendsto (fun j => R (k j + 1)) atTop (𝓝 (F L)))
    (E : Set ℝ) (hE : E.Finite)
    (h1 : ∀ x ∈ clusterSet R, V (F x) ≤ V x)
    (h2 : ∀ x ∈ clusterSet R, V (F x) = V x → V x ∈ E)
    {a b : Matrix (Fin 4) (Fin 4) ℝ} (ha : a ∈ clusterSet R) (hb : b ∈ clusterSet R) :
    ¬ V a < V b := by
  intro hab
  obtain ⟨c, ⟨hc1, hc2⟩, hcE⟩ : ∃ c, c ∈ Set.Ioo (V a) (V b) ∧ c ∉ E := by
    obtain ⟨c, hc⟩ := ((Set.Ioo_infinite hab).sdiff hE).nonempty
    exact ⟨c, hc.1, hc.2⟩
  have hA : ∃ N, ∀ n ≥ N, V (R n) ≤ c → V (R (n + 1)) ≤ c := by
    by_contra hA
    push Not at hA
    have hfreq : ∃ᶠ n in atTop, V (R n) ≤ c ∧ c < V (R (n + 1)) :=
      Filter.frequently_atTop.mpr hA
    obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨x, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq (fun n => hRK (φ n))
    have hk : StrictMono (φ ∘ ψ) := hφ.comp hψ
    have hlim' : Tendsto (fun j => R ((φ ∘ ψ) j)) atTop (𝓝 x) := hlim
    have hx : x ∈ clusterSet R := mem_of_subseq hk hlim'
    have hnext := hF (φ ∘ ψ) x hk hlim'
    have hVx : V x ≤ c :=
      le_of_tendsto' ((hV.tendsto x).comp hlim') (fun j => (hP (ψ j)).1)
    have hVFx : c ≤ V (F x) :=
      ge_of_tendsto' ((hV.tendsto (F x)).comp hnext) (fun j => (hP (ψ j)).2.le)
    have hle := h1 x hx
    have heq : V (F x) = V x := by linarith
    have hmem := h2 x hx heq
    have hcx : V x = c := by linarith
    rw [hcx] at hmem
    exact hcE hmem
  obtain ⟨N, hN⟩ := hA
  have hfa : ∃ᶠ n in atTop, V (R n) < c :=
    ((mem_clusterSet_iff R a).mp ha).frequently ((isOpen_lt hV continuous_const).mem_nhds hc1)
  obtain ⟨n, hn, hVn⟩ := Filter.frequently_atTop.mp hfa N
  have hstay : ∀ m, n ≤ m → V (R m) ≤ c := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hVn.le
    | succ m hm ih => exact hN m (hn.trans hm) ih
  have hfb : ∃ᶠ n in atTop, c < V (R n) :=
    ((mem_clusterSet_iff R b).mp hb).frequently ((isOpen_lt continuous_const hV).mem_nhds hc2)
  obtain ⟨m, hm, hVm⟩ := Filter.frequently_atTop.mp hfb n
  linarith [hstay m hm]

lemma cluster_K4 {R : ℕ → Matrix (Fin 4) (Fin 4) ℝ} (hRK : ∀ n, R n ∈ K4)
    {x : Matrix (Fin 4) (Fin 4) ℝ} (hx : x ∈ clusterSet R) : x ∈ K4 := by
  obtain ⟨ψ, _, hlim⟩ := subseq_of_mem hx
  exact FixedPoints.Proofs.GC4.cluster_set_forward_invariant.k4_closed.mem_of_tendsto hlim
    (Eventually.of_forall fun j => hRK (ψ j))

lemma nonneg_kernel_of_cluster (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hRK : ∀ n, R n ∈ K4) {x : Matrix (Fin 4) (Fin 4) ℝ} (hx : x ∈ clusterSet R) :
    ∃ α : Fin 4 → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ x *ᵥ α = 0 := by
  have hmu := FixedPoints.GC4.mu_tends_zero_along_orbits R hR
  let S : Matrix (Fin 4) (Fin 4) ℝ → Set ℝ := fun A =>
    {t | ∃ α : Fin 4 → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ t = α ⬝ᵥ A *ᵥ α}
  have hne : ∀ A, (S A).Nonempty := by
    intro A
    refine ⟨_, Pi.single 0 1, ?_, ?_, rfl⟩
    · intro i
      by_cases h : i = 0
      · subst h; simp
      · simp [h]
    · simp
  have hnn : ∀ n, ∀ t ∈ S (R n), 0 ≤ t := by
    rintro n t ⟨α, -, -, rfl⟩
    simpa using (hRK n).1.1.dotProduct_mulVec_nonneg α
  have hmu2 : ∀ n, mu (R n) ^ 2 = sInf (S (R n)) := by
    intro n
    exact Real.sq_sqrt (Real.sInf_nonneg (hnn n))
  have hchoose : ∀ n : ℕ, ∃ α : Fin 4 → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧
      α ⬝ᵥ R n *ᵥ α < mu (R n) ^ 2 + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨t, ⟨α, hα0, hα1, rfl⟩, ht⟩ :=
      Real.lt_sInf_add_pos (hne (R n)) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    exact ⟨α, hα0, hα1, by rw [hmu2]; exact ht⟩
  choose α hα0 hα1 hαq using hchoose
  obtain ⟨ψ, hψ, hlim⟩ := subseq_of_mem hx
  have hαI : ∀ j, α (ψ j) ∈ Set.Icc (0 : Fin 4 → ℝ) 1 := by
    intro j
    constructor
    · intro i; exact hα0 _ i
    · intro i
      have h := Finset.single_le_sum (fun k _ => hα0 (ψ j) k) (Finset.mem_univ i)
      rw [hα1] at h
      exact h
  obtain ⟨a, haI, χ, hχ, hlima⟩ := isCompact_Icc.tendsto_subseq hαI
  have hlima' : Tendsto (fun j => α (ψ (χ j))) atTop (𝓝 a) := hlima
  have hlimR : Tendsto (fun j => R (ψ (χ j))) atTop (𝓝 x) := hlim.comp hχ.tendsto_atTop
  have hq : Tendsto (fun j => α (ψ (χ j)) ⬝ᵥ R (ψ (χ j)) *ᵥ α (ψ (χ j))) atTop
      (𝓝 (a ⬝ᵥ x *ᵥ a)) := by
    have hc : Continuous (fun p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) =>
        p.2 ⬝ᵥ p.1 *ᵥ p.2) :=
      continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
    exact (hc.tendsto (x, a)).comp (hlimR.prodMk_nhds hlima')
  have hk : Tendsto (fun j => ψ (χ j)) atTop atTop := (hψ.comp hχ).tendsto_atTop
  have hub : Tendsto (fun j => mu (R (ψ (χ j))) ^ 2 + 1 / (((ψ (χ j) : ℕ) : ℝ) + 1)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun k => mu (R k) ^ 2) atTop (𝓝 0) := by
      simpa using hmu.pow 2
    have h2 := (h1.add tendsto_one_div_add_atTop_nhds_zero_nat).comp hk
    simpa [Function.comp_def] using h2
  have hq0 : Tendsto (fun j => α (ψ (χ j)) ⬝ᵥ R (ψ (χ j)) *ᵥ α (ψ (χ j))) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => ?_) (fun j => (hαq _).le) hub
    simpa using (hRK _).1.1.dotProduct_mulVec_nonneg (α (ψ (χ j)))
  have hzero : a ⬝ᵥ x *ᵥ a = 0 := tendsto_nhds_unique hq hq0
  have hxK := cluster_K4 hRK hx
  refine ⟨a, fun i => haI.1 i, ?_, ?_⟩
  · have hs : Tendsto (fun j => ∑ i, α (ψ (χ j)) i) atTop (𝓝 (∑ i, a i)) :=
      tendsto_finsetSum _ (fun i _ => ((continuous_apply i).tendsto a).comp hlima')
    simp_rw [hα1] at hs
    exact (tendsto_nhds_unique tendsto_const_nhds hs).symm
  · exact hxK.1.1.dotProduct_mulVec_zero_iff.mp (by simpa using hzero)

noncomputable def simplexX : Matrix (Fin 4) (Fin 3) ℝ :=
  (Real.sqrt 3)⁻¹ • !![1, 1, 1; 1, -1, -1; -1, 1, -1; -1, -1, 1]

lemma simplexX_reg : IsRegularSimplexMatrix simplexX := by
  have hs : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  constructor
  · intro i
    fin_cases i <;> simp [simplexX, Fin.sum_univ_three, sq] <;> linarith [hs]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [simplexX, Fin.sum_univ_three] at hij ⊢ <;> linarith [hs]

noncomputable def Mf (A : Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((3 / 4 : ℝ) • simplexXᵀ) * (diagonal z * A * diagonal z) * ((3 / 4 : ℝ) • simplexXᵀ)ᵀ

lemma Mf_cont : Continuous (fun p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) => Mf p.1 p.2) := by
  unfold Mf
  fun_prop

open FixedPoints.Proofs.GC4.representation_over_regular_simplex in
lemma Mf_metric (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A ∈ CFP.CorrelationMatrices 4)
    (hr : A.rank = 3) (z : Fin 4 → ℝ) (hz : ∀ i, 0 < z i) (hker : A *ᵥ z = 0) :
    IsSimplexMetric simplexX A (Mf A z) := by
  have hX := simplexX_reg
  let X := simplexX
  let B := diagonal z * A * diagonal z
  let L := (3 / 4 : ℝ) • Xᵀ
  let M := L * B * Lᵀ
  have hMdef : Mf A z = M := rfl
  rw [hMdef]
  have hB : B.PosSemidef := by
    simpa [B] using hA.1.mul_mul_conjTranspose_same (diagonal z)
  have hM : M.PosSemidef := by
    simpa [M] using hB.mul_mul_conjTranspose_same L
  have hb : B *ᵥ ones 4 = 0 := by
    have hd : diagonal z *ᵥ ones 4 = z := by ext i; simp [mulVec_diagonal, ones]
    simp only [B, ← mulVec_mulVec, hd, hker, mulVec_zero]
  have hsym : Bᵀ = B := by simpa using hB.isHermitian.eq
  have hH : (H 4)ᵀ = H 4 := by
    ext i j
    simp [H, Matrix.one_apply, onesMat, eq_comm]
  have hgram : X * M * Xᵀ = B := by
    calc
      X * M * Xᵀ = (X * L) * B * (X * L)ᵀ := by
        simp only [M, transpose_mul, Matrix.mul_assoc]
      _ = H 4 * B * H 4 := by rw [simplex_projection X hX, hH]
      _ = B := by rw [(centered_H B hsym hb).1, (centered_H B hsym hb).2]
  have hdiag (i : Fin 4) : Real.sqrt ((X * M * Xᵀ) i i) = z i := by
    rw [hgram]
    have he : B i i = z i ^ 2 := by simp [B, mul_diagonal, diagonal_mul, hA.2 i, pow_two]
    rw [he, Real.sqrt_sq (hz i).le]
  have hrep : A = diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) *
      (X * M * Xᵀ) * diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) := by
    simp only [hdiag]
    rw [hgram]
    ext i j
    simp only [B, mul_diagonal, diagonal_mul]
    field_simp [(hz i).ne', (hz j).ne']
  have hmrank : M.rank = 3 := by
    apply le_antisymm (by simpa using M.rank_le_card_width)
    calc
      3 = A.rank := hr.symm
      _ ≤ (X * M * Xᵀ).rank := by
        conv_lhs => rw [hrep]
        exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      _ ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact ⟨hX, hM.posDef_iff_mulVec_injective.mpr (full_rank_injective M hmrank), hrep⟩

lemma pearson_T : pearson FPC.T = FPC.T := by
  apply sub_eq_zero.mp
  apply FixedPoints.FPC.zero_exact_residuals_rational_representatives
  · unfold FPC.T
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  · intro i
    fin_cases i
    · exact ⟨0, 1, by norm_num [FPC.T, onesMat]⟩
    · exact ⟨0, 1, by norm_num [FPC.T, onesMat]⟩
    · exact ⟨0, 2, by norm_num [FPC.T, onesMat]⟩
    · exact ⟨0, 3, by norm_num [FPC.T, onesMat]⟩

open FixedPoints.Proofs.GC4.condition_number_does_not_decrease in
lemma no_positive_cluster (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hrank : ∀ k, (R k).rank = 3) (hRK : ∀ n, R n ∈ K4) (hU : FPC.U ∈ clusterSet R)
    (v : ℕ → Fin 4 → ℝ) (hv : ∀ n, R n *ᵥ v n = 0) (hvpos : ∀ n i, 0 < v n i)
    {ψ : ℕ → ℕ} {x : Matrix (Fin 4) (Fin 4) ℝ} (hψ : StrictMono ψ)
    (hlim : Tendsto (R ∘ ψ) atTop (𝓝 x)) (u : Fin 4 → ℝ) (hu : ∀ i, 0 < u i)
    (hxu : x *ᵥ u = 0) (hx3 : x.rank = 3) (hxK : x ∈ K4)
    (hlimu : Tendsto (fun j => ‖v (ψ j)‖⁻¹ • v (ψ j)) atTop (𝓝 u)) : False := by
  let M := fun k => Mf (R k) (v k)
  have hM : ∀ k, IsSimplexMetric simplexX (R k) (M k) := fun k =>
    Mf_metric (R k) (hRK k).1 (hrank k) (v k) (hvpos k) (hv k)
  have hnot : ¬ ∃ c : ℝ, 0 < c ∧ M 0 = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro hc
    have hT := FixedPoints.GC4.scalar_metric_gives_t simplexX (R 0) (M 0) (hM 0) hc
    have hall : ∀ n, R n = FPC.T := by
      intro n
      induction n with
      | zero => exact hT
      | succ n ih => rw [hR.2 n, ih, pearson_T]
    obtain ⟨φ, _, hφ⟩ := subseq_of_mem hU
    have h : R ∘ φ = fun _ => FPC.T := by funext j; simp [hall]
    rw [h] at hφ
    have hUT : FPC.U = FPC.T := tendsto_nhds_unique hφ tendsto_const_nhds
    have h03 := congrFun (congrFun hUT 0) 3
    have hU03 : FPC.U 0 3 = 0 := by simp [FPC.U]
    have hT03 : FPC.T 0 3 = -1 / 3 := by
      simp [FPC.T, onesMat]
      norm_num
    rw [hU03, hT03] at h03
    norm_num at h03
  have hdiv := FixedPoints.GC4.condition_number_diverges simplexX R M hR hM hnot
  have hdivψ : Tendsto (fun j => conditionNumber (M (ψ j))) atTop atTop :=
    hdiv.comp hψ.tendsto_atTop
  have hvne : ∀ n, v n ≠ 0 := fun n h => by
    have := hvpos n 0
    rw [h] at this
    simp at this
  let N := fun j => Mf (R (ψ j)) (‖v (ψ j)‖⁻¹ • v (ψ j))
  have hN : ∀ j, IsSimplexMetric simplexX (R (ψ j)) (N j) := by
    intro j
    apply Mf_metric (R (ψ j)) (hRK _).1 (hrank _)
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hvne _))) (hvpos _ i)
    · rw [mulVec_smul, hv, smul_zero]
  have hNcond : ∀ j, conditionNumber (N j) = conditionNumber (M (ψ j)) := by
    intro j
    obtain ⟨c, hc, he⟩ := metrics_proportional simplexX (R (ψ j)) (M (ψ j)) (N j) (hM _) (hN j)
    exact condition_scale (M (ψ j)) (N j) (hM _).2.1 (hN j).2.1 c hc he
  have hxM : IsSimplexMetric simplexX x (Mf x u) := Mf_metric x hxK.1 hx3 u hu hxu
  have h1 : Tendsto (fun j => (R (ψ j), ‖v (ψ j)‖⁻¹ • v (ψ j))) atTop (𝓝 (x, u)) :=
    hlim.prodMk_nhds hlimu
  have h2 := (Mf_cont.tendsto (x, u)).comp h1
  have hNlim : Tendsto N atTop (𝓝 (Mf x u)) := by
    simp only [Function.comp_def] at h2
    exact h2
  have hcl := FixedPoints.Proofs.GC4.condition_number_diverges.condition_tendsto N (Mf x u)
    (fun j => (hN j).2.1) hxM.2.1 hNlim
  simp_rw [hNcond] at hcl
  exact not_tendsto_nhds_of_tendsto_atTop hdivψ _ hcl

lemma hps3 (u : Fin 4 → ℝ) (h0 : 0 < u 0) (h1 : 0 < u 1) (h2 : 0 < u 2) (h3 : u 3 = 0) :
    HasPositiveSupport u 3 := by
  refine ⟨fun i => by fin_cases i <;> simp [h0.le, h1.le, h2.le, h3], ?_⟩
  have : {i : Fin 4 | 0 < u i} = ↑({0, 1, 2} : Finset (Fin 4)) := by
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  rw [this, Set.ncard_coe_finset]
  rfl

lemma U_ker (u : Fin 4 → ℝ) (h : FPC.U *ᵥ u = 0) : u 1 = u 0 ∧ u 2 = u 0 ∧ u 3 = 0 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp [FPC.U, mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
  refine ⟨by linarith, by linarith, by linarith⟩

lemma U_mem_orb : FPC.U ∈ FPC.Orb FPC.U := ⟨Equiv.refl (Fin 4), rfl⟩

lemma U_props : FPC.U.rank = 3 ∧ FPC.U ∈ FixedPointSet 4 := by
  have h := (FixedPoints.FPC.four_triangle_orthogonal_point_fixed_points (by norm_num)).2
    FPC.U U_mem_orb
  exact ⟨h.1, h.2.1⟩

lemma U_kervec : FPC.U *ᵥ ![1, 1, 1, 0] = 0 := by
  ext i
  fin_cases i <;> simp [FPC.U, mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

lemma V_U_pos : 0 < supportThreeVolume FPC.U := by
  have hne : (![1, 1, 1, 0] : Fin 4 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  apply FixedPoints.Proofs.GC4.volume_monotonicity.volume_positive FPC.U U_props.2.1.1
    ![1, 1, 1, 0] (ker_eq_span FPC.U U_props.1 _ hne U_kervec)
    (hps3 _ (by simp) (by simp) (by simp) (by simp))
  simp

lemma sign_of_limit (w u : Fin 4 → ℝ) (i : Fin 4) (hpos : 0 < w i → 0 ≤ u i)
    (hneg : w i < 0 → u i ≤ 0) (hzero : w i = 0 → u i = 0) :
    (0 < u i → 0 < w i) ∧ (u i < 0 → w i < 0) := by
  constructor
  · intro hu
    rcases lt_trichotomy (w i) 0 with h | h | h
    · linarith [hneg h]
    · linarith [hzero h]
    · exact h
  · intro hu
    rcases lt_trichotomy (w i) 0 with h | h | h
    · exact h
    · linarith [hzero h]
    · linarith [hpos h]

lemma exists_good_kernel (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hrank : ∀ k, (R k).rank = 3) (hU : FPC.U ∈ clusterSet R) :
    ∃ w : Fin 4 → ℝ, w ≠ 0 ∧ LinearMap.ker (R 0).mulVecLin = Submodule.span ℝ {w} ∧
      0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2 := by
  obtain ⟨w₀, hw₀, hRw₀⟩ := exists_ker (R 0) (hrank 0)
  have hker₀ := ker_eq_span (R 0) (hrank 0) w₀ hw₀ hRw₀
  obtain ⟨v, -, -, hvprop⟩ :=
    FixedPoints.GC4.kernel_support_signs_persist R w₀ hR (hrank 0) hker₀
  have hvp := fun n => hvprop n (fun k _ => hrank k)
  have hRv : ∀ n, R n *ᵥ v n = 0 := fun n => by
    have h : v n ∈ Submodule.span ℝ {v n} := Submodule.mem_span_singleton_self _
    rw [← (hvp n).1] at h
    exact h
  obtain ⟨ψ, -, hlim⟩ := subseq_of_mem hU
  obtain ⟨u, χ, -, hun, hUu, hpos, hneg, hzero, -⟩ :=
    limit_kernel R v w₀ hw₀ hRv (fun n i => (hvp n).2.2 i) hlim
  obtain ⟨hu1, hu2, hu3⟩ := U_ker u hUu
  have hu0 : u 0 ≠ 0 := by
    intro h0
    have : u = 0 := by
      ext i
      fin_cases i <;> simp [h0, hu1, hu2, hu3]
    rw [this] at hun
    simp at hun
  have hs := fun i => sign_of_limit w₀ u i (hpos i) (hneg i) (hzero i)
  rcases lt_or_gt_of_ne hu0 with hn0 | hp0
  · refine ⟨-w₀, neg_ne_zero.mpr hw₀, ?_, ?_, ?_, ?_⟩
    · rw [hker₀, show -w₀ = (-1 : ℝ) • w₀ by simp]
      exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num)) w₀).symm
    · simpa using (hs 0).2 hn0
    · simpa using (hs 1).2 (by rw [hu1]; exact hn0)
    · simpa using (hs 2).2 (by rw [hu2]; exact hn0)
  · refine ⟨w₀, hw₀, hker₀, ?_, ?_, ?_⟩
    · exact (hs 0).1 hp0
    · exact (hs 1).1 (by rw [hu1]; exact hp0)
    · exact (hs 2).1 (by rw [hu2]; exact hp0)

lemma omega_kernel (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hrank : ∀ k, (R k).rank = 3) (hRK : ∀ n, R n ∈ K4) (hU : FPC.U ∈ clusterSet R)
    (w : Fin 4 → ℝ) (hw : w ≠ 0) (hw0 : 0 < w 0) (hw1 : 0 < w 1) (hw2 : 0 < w 2)
    (v : ℕ → Fin 4 → ℝ) (hRv : ∀ n, R n *ᵥ v n = 0)
    (hsign : ∀ n i, (0 < v n i ↔ 0 < w i) ∧ (v n i < 0 ↔ w i < 0))
    (x : Matrix (Fin 4) (Fin 4) ℝ) (hx : x ∈ clusterSet R) (hx3 : x.rank = 3) :
    ∃ u : Fin 4 → ℝ, LinearMap.ker x.mulVecLin = Submodule.span ℝ {u} ∧ x *ᵥ u = 0 ∧
      u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧ (u 3 = 0 ∨ ∃ i : Fin 3, u i.castSucc = 0) := by
  obtain ⟨ψ, hψ, hlim⟩ := subseq_of_mem hx
  obtain ⟨u, χ, hχ, hun, hxu, hpos, hneg, hzero, hlimu⟩ :=
    limit_kernel R v w hw hRv hsign hlim
  have hune : u ≠ 0 := by
    intro h
    rw [h] at hun
    simp at hun
  have hkerx := ker_eq_span x hx3 u hune hxu
  have hu0 : 0 ≤ u 0 := hpos 0 hw0
  have hu1 : 0 ≤ u 1 := hpos 1 hw1
  have hu2 : 0 ≤ u 2 := hpos 2 hw2
  rcases lt_trichotomy (w 3) 0 with h3 | h3 | h3
  · have hu3 : u 3 = 0 := by
      obtain ⟨α, hα0, hα1, hxα⟩ := nonneg_kernel_of_cluster R hR hRK hx
      have hαspan : α ∈ Submodule.span ℝ {u} := by
        rw [← hkerx]
        exact hxα
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hαspan
      have hαt : ∀ i, α i = t * u i := fun i => by rw [← ht]; simp
      by_contra hne
      have hu3n : u 3 < 0 := lt_of_le_of_ne (hneg 3 h3) hne
      have ht0 : t ≤ 0 := by
        have := hα0 3
        rw [hαt] at this
        nlinarith
      have ha0 : α 0 = 0 := le_antisymm (by rw [hαt]; nlinarith) (hα0 0)
      have ha1 : α 1 = 0 := le_antisymm (by rw [hαt]; nlinarith) (hα0 1)
      have ha2 : α 2 = 0 := le_antisymm (by rw [hαt]; nlinarith) (hα0 2)
      have ha3 : α 3 = 1 := by
        rw [Fin.sum_univ_four, ha0, ha1, ha2] at hα1
        linarith
      have h33 := congrFun hxα 3
      simp [mulVec, dotProduct, Fin.sum_univ_four, ha0, ha1, ha2, ha3] at h33
      have hdiag := (cluster_K4 hRK hx).1.2 3
      rw [hdiag] at h33
      norm_num at h33
    refine ⟨u, hkerx, hxu, hune, ?_, Or.inl hu3⟩
    intro i
    fin_cases i <;> simp [hu0, hu1, hu2, hu3]
  · have hu3 : u 3 = 0 := hzero 3 h3
    refine ⟨u, hkerx, hxu, hune, ?_, Or.inl hu3⟩
    intro i
    fin_cases i <;> simp [hu0, hu1, hu2, hu3]
  · have hu3 : 0 ≤ u 3 := hpos 3 h3
    have hnn : ∀ i, 0 ≤ u i := by
      intro i
      fin_cases i <;> simp [hu0, hu1, hu2, hu3]
    have hnot : ¬ ∀ i, 0 < u i := by
      intro hall
      have hwpos : ∀ i, 0 < w i := by
        intro i
        fin_cases i
        · exact hw0
        · exact hw1
        · exact hw2
        · exact h3
      have hvpos : ∀ n i, 0 < v n i := fun n i => (hsign n i).1.mpr (hwpos i)
      exact no_positive_cluster R hR hrank hRK hU v hRv hvpos (hψ.comp hχ)
        (hlim.comp hχ.tendsto_atTop) u hall hxu hx3 (cluster_K4 hRK hx) hlimu
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hui : u i = 0 := le_antisymm hi (hnn i)
    refine ⟨u, hkerx, hxu, hune, hnn, ?_⟩
    fin_cases i
    · exact Or.inr ⟨0, hui⟩
    · exact Or.inr ⟨1, hui⟩
    · exact Or.inr ⟨2, hui⟩
    · exact Or.inl hui

lemma V_step (x : Matrix (Fin 4) (Fin 4) ℝ) (hND : NaturalDomain x) (hxr : x.rank ≤ 3)
    (hker3 : x.rank = 3 → ∃ u : Fin 4 → ℝ, LinearMap.ker x.mulVecLin = Submodule.span ℝ {u} ∧
      x *ᵥ u = 0 ∧ u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧ (u 3 = 0 ∨ ∃ i : Fin 3, u i.castSucc = 0)) :
    supportThreeVolume (pearson x) ≤ supportThreeVolume x ∧
      (supportThreeVolume (pearson x) = supportThreeVolume x →
        supportThreeVolume x = 0 ∨ x = FPC.U) := by
  rcases lt_or_eq_of_le hxr with hlt | heq
  · have h1 : supportThreeVolume x = 0 := V_rank_le_two x (by omega)
    have h2 : supportThreeVolume (pearson x) = 0 :=
      V_rank_le_two _ ((rank_pearson_le x hND).trans (by omega))
    rw [h1, h2]
    exact ⟨le_rfl, fun _ => Or.inl rfl⟩
  · obtain ⟨u, hker, hxu, hune, hnn, hcase⟩ := hker3 heq
    by_cases hz : ∃ i : Fin 3, u i.castSucc = 0
    · obtain ⟨i, hi⟩ := hz
      have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) x hND
      have h1 : supportThreeVolume x = 0 := V_zero_of_minor x i (minor_zero x u hune hxu _ hi)
      have h2 : supportThreeVolume (pearson x) = 0 := by
        apply V_zero_of_minor _ i
        apply minor_zero (pearson x) (diagonal (rowLen x) *ᵥ u) _ (pearson_kernel x hND u hxu)
        · simp [mulVec_diagonal, hi]
        · intro h
          apply hune
          ext j
          have := congrFun h j
          simp only [mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at this
          rcases this with h' | h'
          · exact absurd h' (hd j).ne'
          · simpa using h'
      rw [h1, h2]
      exact ⟨le_rfl, fun _ => Or.inl rfl⟩
    · push Not at hz
      have hu3 : u 3 = 0 := hcase.resolve_right (by push Not; exact hz)
      have hu0 : 0 < u 0 := lt_of_le_of_ne (hnn 0) (by simpa using (hz 0).symm)
      have hu1 : 0 < u 1 := lt_of_le_of_ne (hnn 1) (by simpa using (hz 1).symm)
      have hu2 : 0 < u 2 := lt_of_le_of_ne (hnn 2) (by simpa using (hz 2).symm)
      have hstep := FixedPoints.Proofs.GC4.volume_monotonicity.one_step x hND heq u hker
        (hps3 u hu0 hu1 hu2 hu3) hu3
      exact ⟨hstep.1, fun he => Or.inr (hstep.2 he)⟩

theorem core (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hrank : ∀ k, (R k).rank = 3) (hRK : ∀ k, R k ∈ K4) (hU : FPC.U ∈ clusterSet R) :
    ∃ L, Tendsto R atTop (𝓝 L) := by
  obtain ⟨w, hw, hker0, hw0, hw1, hw2⟩ := exists_good_kernel R hR hrank hU
  obtain ⟨v, -, -, hvprop⟩ :=
    FixedPoints.GC4.kernel_support_signs_persist R w hR (hrank 0) hker0
  have hvp := fun n => hvprop n (fun k _ => hrank k)
  have hRv : ∀ n, R n *ᵥ v n = 0 := fun n => by
    have h : v n ∈ Submodule.span ℝ {v n} := Submodule.mem_span_singleton_self _
    rw [← (hvp n).1] at h
    exact h
  have hH : ∀ x ∈ clusterSet R, supportThreeVolume (pearson x) ≤ supportThreeVolume x ∧
      (supportThreeVolume (pearson x) = supportThreeVolume x →
        supportThreeVolume x = 0 ∨ x = FPC.U) := by
    intro x hx
    exact V_step x (FixedPoints.Proofs.GC4.cluster_set_forward_invariant.k4_legal
      (cluster_K4 hRK hx)) ((FixedPoints.GC4.rank_cluster_set R hR).1 x hx)
      (omega_kernel R hR hrank hRK hU w hw hw0 hw1 hw2 v hRv (fun n i => (hvp n).2.2 i) x hx)
  have hinv := FixedPoints.GC4.cluster_set_forward_invariant R hR
  have hlyap : ∀ a ∈ clusterSet R, ∀ b ∈ clusterSet R,
      ¬ supportThreeVolume a < supportThreeVolume b := by
    intro a ha b hb
    apply lyapunov_const R pearson supportThreeVolume K4
      (FixedPoints.GC4.k4_compact_invariant FPC.U).1 hRK V_cont hinv.2.2
      {0, supportThreeVolume FPC.U} (by simp) (fun x hx => (hH x hx).1) _ ha hb
    intro x hx he
    rcases (hH x hx).2 he with h | h
    · simp [h]
    · simp [h]
  have hconst : ∀ x ∈ clusterSet R, supportThreeVolume x = supportThreeVolume FPC.U := by
    intro x hx
    exact le_antisymm (not_lt.mp (hlyap FPC.U hU x hx)) (not_lt.mp (hlyap x hx _ hU))
  have hsub : clusterSet R ⊆ {FPC.U} := by
    intro x hx
    have hVx := hconst x hx
    have hFx : pearson x ∈ clusterSet R := hinv.1 ⟨x, hx, rfl⟩
    have hVFx : supportThreeVolume (pearson x) = supportThreeVolume x :=
      (hconst _ hFx).trans hVx.symm
    rcases (hH x hx).2 hVFx with h | h
    · exfalso
      rw [hVx] at h
      linarith [V_U_pos]
    · exact h
  obtain ⟨L, -, hL⟩ := FixedPoints.GC4.finite_sets_cluster_points R {FPC.U} hR
    (Set.finite_singleton _) (by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact U_props.2) hsub
  exact ⟨L, hL⟩

lemma pearson_perm (A : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin 4)) :
    pearson (A.submatrix σ σ) = (pearson A).submatrix σ σ := by
  have hH : (H 4).submatrix σ σ = H 4 := by
    ext i j
    simp [H, onesMat, Matrix.one_apply, σ.injective.eq_iff]
  have hRHR : (A.submatrix σ σ) * H 4 * (A.submatrix σ σ) = (A * H 4 * A).submatrix σ σ := by
    calc (A.submatrix σ σ) * H 4 * (A.submatrix σ σ)
        = (A.submatrix σ σ) * (H 4).submatrix σ σ * (A.submatrix σ σ) := by rw [hH]
      _ = (A * H 4 * A).submatrix σ σ := by
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
  have hlen : ∀ i, rowLen (A.submatrix σ σ) i = rowLen A (σ i) := by
    intro i
    simp only [rowLen, rowLenSq, hRHR, submatrix_apply]
  unfold pearson
  rw [hRHR]
  ext i j
  simp [diagonal_mul, mul_diagonal, hlen]

lemma natural_perm (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : NaturalDomain A)
    (σ : Equiv.Perm (Fin 4)) : NaturalDomain (A.submatrix σ σ) := by
  refine ⟨hA.1.submatrix σ, fun i => hA.2.1 (σ i), ?_⟩
  intro h
  apply hA.2.2
  have hA' : A = (A.submatrix σ σ).submatrix σ.symm σ.symm := by
    ext i j
    simp
  rw [hA', h]
  ext i j
  simp [onesMat]

theorem main (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hQ : ∃ Q ∈ clusterSet R, Q ∈ FPC.Orb FPC.U) : ∃ L, Tendsto R atTop (𝓝 L) := by
  obtain ⟨Q, hQ, π, rfl⟩ := hQ
  set R' : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun k => (R k).submatrix π.symm π.symm with hR'def
  have hR' : IsLegalOrbit R' := by
    refine ⟨fun k => natural_perm _ (hR.1 k) _, fun k => ?_⟩
    simp only [R']
    rw [hR.2 k, pearson_perm]
  have hsubc : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.submatrix π.symm π.symm) :=
    continuous_id.matrix_submatrix _ _
  have hU' : FPC.U ∈ clusterSet R' := by
    obtain ⟨ψ, hψ, hlim⟩ := subseq_of_mem hQ
    apply mem_of_subseq hψ
    have h := (hsubc.tendsto _).comp hlim
    have he : (FPC.U.submatrix π π).submatrix π.symm π.symm = FPC.U := by
      ext i j
      simp
    rw [he] at h
    exact h
  have hlsc := (FixedPoints.GC4.rank_cluster_set R' hR').2.2.1
  have hge : ∀ k, 3 ≤ (R' k).rank := by
    intro k
    by_contra hk
    push Not at hk
    have hmono : ∀ m, k ≤ m → (R' m).rank ≤ 2 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => omega
      | succ m hm ih =>
        rw [hR'.2 m]
        exact (rank_pearson_le _ (hR'.1 m)).trans ih
    obtain ⟨ψ, hψ, hlim⟩ := subseq_of_mem hU'
    have hclosed : IsClosed ((fun M : Matrix (Fin 4) (Fin 4) ℝ => M.rank) ⁻¹' Set.Iic 2) :=
      hlsc.isClosed_preimage 2
    have hmem : FPC.U ∈ (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.rank) ⁻¹' Set.Iic 2 :=
      hclosed.mem_of_tendsto hlim (by
        filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop k)] with j hj
        exact hmono _ hj)
    have := U_props.1
    simp only [Set.mem_preimage, Set.mem_Iic] at hmem
    omega
  have hle : ∀ k, 1 ≤ k → (R' k).rank ≤ 3 := (FixedPoints.GC4.rank_cluster_set R' hR').2.1
  set R'' : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun k => R' (k + 1) with hR''def
  have hR'' : IsLegalOrbit R'' := ⟨fun k => hR'.1 (k + 1), fun k => hR'.2 (k + 1)⟩
  have hrank'' : ∀ k, (R'' k).rank = 3 := fun k =>
    le_antisymm (hle (k + 1) (by omega)) (hge (k + 1))
  have hK'' : ∀ k, R'' k ∈ K4 := by
    intro k
    show R' (k + 1) ∈ K4
    rw [hR'.2 k]
    exact FixedPoints.GC4.f_takes_values_k4 _ (hR'.1 k)
  have hU'' : FPC.U ∈ clusterSet R'' := by
    simp only [clusterSet, Set.mem_iInter] at hU' ⊢
    intro N
    apply closure_mono _ (hU' (N + 1))
    rintro _ ⟨n, hn, rfl⟩
    simp only [Set.mem_Ici] at hn
    refine ⟨n - 1, ?_, ?_⟩
    · simp only [Set.mem_Ici]
      omega
    · show R' (n - 1 + 1) = R' n
      congr 1
      omega
  obtain ⟨L, hL⟩ := core R'' hR'' hrank'' hK'' hU''
  have hL' : Tendsto R' atTop (𝓝 L) := (Filter.tendsto_add_atTop_iff_nat 1).mp hL
  refine ⟨L.submatrix π π, ?_⟩
  have hc2 : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.submatrix π π) :=
    continuous_id.matrix_submatrix _ _
  have h := (hc2.tendsto L).comp hL'
  have he : (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.submatrix π π) ∘ R' = R := by
    funext k
    ext i j
    simp [R']
  rw [he] at h
  exact h

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∃ Q ∈ GC4.clusterSet R, Q ∈ FPC.Orb FPC.U) →
  ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Filter.Tendsto R Filter.atTop (nhds L) := by
  intro R hR hQ
  exact main R hR hQ

end FixedPoints.Proofs.GC4.capture_at_q
