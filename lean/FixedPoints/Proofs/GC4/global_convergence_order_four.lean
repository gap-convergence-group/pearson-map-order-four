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
import FixedPoints.Cards.GC4.nonscalar_orbits_reach_boundary
import FixedPoints.Cards.GC4.boundary_capture
import FixedPoints.Cards.GC4.capture_lower_rank_cluster_points
import FixedPoints.Cards.GC4.convergence_positive_support_three
import FixedPoints.Cards.GC4.mixed_sign_convergence
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
import FixedPoints.Cards.GC4.convergence_antipodal_sector
import FixedPoints.Cards.GC4.kernel_support_signs_persist
import FixedPoints.Cards.GC4.four_kernel_cases
import FixedPoints.Cards.GC4.scalar_metric_gives_t
import FixedPoints.Cards.GC4.representation_over_regular_simplex
import FixedPoints.Cards.GC4.update_simplex_metric
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
import FixedPoints.Cards.GC4.cluster_set_forward_invariant
import FixedPoints.Cards.GC4.f_takes_values_k4
import FixedPoints.Cards.GC4.k4_compact_invariant
import FixedPoints.Cards.GC4.rank_cluster_set
import FixedPoints.Cards.GC4.matrix_form_antipodal_pair
import FixedPoints.Cards.GC4.condition_number_diverges
import FixedPoints.Cards.FPC.zero_exact_residuals_rational_representatives
import FixedPoints.Cards.CFP.rank_bound_singular_fixed_points
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.global_convergence_order_four


lemma shift_legal (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (m : ℕ) :
    GC4.IsLegalOrbit (fun k => R (k + m)) := by
  refine ⟨fun k => hR.1 _, fun k => ?_⟩
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hR.2 (k + m)

lemma kernel_generator (R : Matrix (Fin 4) (Fin 4) ℝ) (hr : R.rank = 3) :
    ∃ w : Fin 4 → ℝ, LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} := by
  have hdim : Module.finrank ℝ (LinearMap.ker R.mulVecLin) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    change R.rank + Module.finrank ℝ (LinearMap.ker R.mulVecLin) =
      Module.finrank ℝ (Fin 4 → ℝ) at h
    norm_num [hr] at h
    omega
  obtain ⟨w, hw, _⟩ := finrank_eq_one_iff'.mp hdim
  refine ⟨w.val, eq_span_singleton_of_mem_of_finrank_eq_one hdim w.property ?_⟩
  intro hzero
  exact hw (Subtype.ext hzero)

lemma support_unperm (w : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) (ε : ℝ) (s : ℕ)
    (h : GC4.HasPositiveSupport (ε • (w ∘ σ)) s) :
    GC4.HasPositiveSupport (ε • w) s := by
  constructor
  · intro i
    simpa using h.1 (σ.symm i)
  · have hc := Set.ncard_preimage_of_injective_subset_range
      (s := {i : Fin 4 | 0 < (ε • w) i}) σ.injective
      (by simp [σ.surjective.range_eq])
    exact hc.symm.trans h.2

lemma simplex_exists : ∃ X : Matrix (Fin 4) (Fin 3) ℝ, GC4.IsRegularSimplexMatrix X := by
  let a := Real.sqrt (1 / 3 : ℝ)
  have ha : a ^ 2 = (1 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  let X : Matrix (Fin 4) (Fin 3) ℝ :=
    !![a, a, a; a, -a, -a; -a, a, -a; -a, -a, a]
  refine ⟨X, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [X, Fin.sum_univ_succ, ha]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [X, Fin.sum_univ_succ, pow_two] <;> nlinarith [ha]

lemma tetrahedron_fixed : pearson FPC.T = FPC.T := by
  apply sub_eq_zero.mp
  apply FixedPoints.FPC.zero_exact_residuals_rational_representatives
  · simp [FPC.T]
  · intro i
    fin_cases i
    · exact ⟨0, 1, by norm_num [FPC.T, onesMat]⟩
    · exact ⟨1, 0, by norm_num [FPC.T, onesMat]⟩
    · exact ⟨2, 0, by norm_num [FPC.T, onesMat]⟩
    · exact ⟨3, 0, by norm_num [FPC.T, onesMat]⟩

lemma convergence_full_support (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (hr : ∀ k, (R k).rank = 3)
    (hw : ∀ k, ∃ w : Fin 4 → ℝ,
      GC4.HasPositiveSupport w 4 ∧ (R k) *ᵥ w = 0) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (𝓝 L) := by
  classical
  obtain ⟨X, hX⟩ := simplex_exists
  have hm : ∀ k, ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      GC4.IsSimplexMetric X (R k) M := by
    intro k
    obtain ⟨M, hM, _⟩ := FixedPoints.GC4.representation_over_regular_simplex X (R k)
      hX ⟨(hR.1 k).1, (hR.1 k).2.1⟩ (hr k) (hw k)
    exact ⟨M, hM⟩
  choose M hM using hm
  by_cases hscalar : ∃ c : ℝ, M 0 = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  · obtain ⟨c, hc⟩ := hscalar
    have hcpos : 0 < c := by
      have hp : 0 < M 0 0 0 := (hM 0).2.1.diag_pos
      simpa [hc] using hp
    have hzero : R 0 = FPC.T :=
      FixedPoints.GC4.scalar_metric_gives_t X (R 0) (M 0) (hM 0) ⟨c, hcpos, hc⟩
    have hconst : ∀ k, R k = FPC.T := by
      intro k
      induction k with
      | zero => exact hzero
      | succ k ih => rw [hR.2 k, ih, tetrahedron_fixed]
    exact ⟨FPC.T, tendsto_const_nhds.congr'
      (Filter.Eventually.of_forall (fun k => (hconst k).symm))⟩
  · have hdiv := FixedPoints.GC4.condition_number_diverges X R M hR hM
      (fun ⟨c, _, hc⟩ => hscalar ⟨c, hc⟩)
    exact (FixedPoints.GC4.nonscalar_orbits_reach_boundary R X M hR hM hscalar hdiv).2

lemma convergence_rank_three (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (hr : ∀ k, (R k).rank = 3) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (𝓝 L) := by
  classical
  by_cases hmove : ∃ k, R (k + 1) ≠ R k
  swap
  · have hstep : ∀ k, R (k + 1) = R k := by simpa using hmove
    have hconst : ∀ k, R k = R 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact (hstep k).trans ih
    exact ⟨R 0, tendsto_const_nhds.congr'
      (Filter.Eventually.of_forall (fun k => (hconst k).symm))⟩
  have hcorr : ∀ k, R k ∈ CFP.CorrelationMatrices 4 :=
    fun k => ⟨(hR.1 k).1, (hR.1 k).2.1⟩
  obtain ⟨w, hker⟩ := kernel_generator (R 0) (hr 0)
  obtain ⟨σ, ε, hε, hcases⟩ :=
    FixedPoints.GC4.four_kernel_cases (R 0) w (hcorr 0) (hr 0) hker
  have hεzero : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hker' : LinearMap.ker (R 0).mulVecLin = Submodule.span ℝ {ε • w} := by
    rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hεzero)]
    exact hker
  obtain ⟨v, _, _, hv⟩ :=
    FixedPoints.GC4.kernel_support_signs_persist R (ε • w) hR (hr 0) hker'
  have hspan : ∀ k, LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {v k} :=
    fun k => (hv k (fun j _ => hr j)).1
  have hsign : ∀ k i, (0 < v k i ↔ 0 < (ε • w) i) ∧
      (v k i < 0 ↔ (ε • w) i < 0) :=
    fun k => (hv k (fun j _ => hr j)).2.2
  have hsupp : ∀ s, GC4.HasPositiveSupport (ε • w) s →
      ∀ k, GC4.HasPositiveSupport (v k) s := by
    intro s hs k
    constructor
    · intro i
      exact le_of_not_gt (fun hn => (not_lt_of_ge (hs.1 i)) ((hsign k i).2.mp hn))
    · have heq : {i | 0 < v k i} = {i | 0 < (ε • w) i} :=
        Set.ext (fun i => (hsign k i).1)
      rw [heq]
      exact hs.2
  rcases hcases with htwo | hthree | hmixed | hfour
  · have hs := hsupp 2 (support_unperm w σ ε 2 htwo)
    apply FixedPoints.Proofs.GC4.convergence_antipodal_sector.solution_weak R hR
    intro k
    exact ⟨hcorr k, FixedPoints.GC4.matrix_form_antipodal_pair (R k)
      (hcorr k) (hr k) ⟨v k, hspan k, hs k⟩⟩
  · have hs := hsupp 3 (support_unperm w σ ε 3 hthree)
    exact (FixedPoints.GC4.convergence_positive_support_three R hR
      (fun k => ⟨hr k, v k, hspan k, hs k⟩) hmove).2
  · obtain ⟨⟨i, hi⟩, j, hj⟩ := hmixed
    exact FixedPoints.GC4.mixed_sign_convergence R hR
      ⟨hcorr 0, hr 0, ε • w, hker', ⟨σ i, hi⟩, ⟨σ j, hj⟩⟩
  · have hs := hsupp 4 (support_unperm w σ ε 4 hfour.2)
    apply convergence_full_support R hR hr
    intro k
    refine ⟨v k, hs k, ?_⟩
    have hmem : v k ∈ LinearMap.ker (R k).mulVecLin := by
      rw [hspan k]
      exact Submodule.subset_span (by simp)
    exact hmem


lemma convergence_legal (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (𝓝 L) := by
  have hmono : Antitone (fun k => (R k).rank) := by
    apply antitone_nat_of_succ_le
    intro k
    obtain ⟨heq, hle, _⟩ :=
      FixedPoints.CFP.rank_bound_singular_fixed_points 4 (by norm_num) (R k) (hR.1 k)
    rw [hR.2 k, heq]
    exact hle.trans (min_le_left _ _)
  by_cases hlow : ∃ k, (R k).rank ≤ 2
  · obtain ⟨m, hm⟩ := hlow
    obtain ⟨L, _, hlim⟩ := FixedPoints.Proofs.GC4.convergence_rank_at_most_two.solution_weak
      (fun k => R (k + m)) (shift_legal R hR m)
      (fun k => (hmono (Nat.le_add_left m k)).trans hm)
    exact ⟨L, (tendsto_add_atTop_iff_nat m).mp hlim⟩
  · have hbound := (FixedPoints.GC4.rank_cluster_set R hR).2.1
    have hr : ∀ k, (R (k + 1)).rank = 3 := by
      intro k
      have hu := hbound (k + 1) (by omega)
      have hl : ¬ (R (k + 1)).rank ≤ 2 := fun h => hlow ⟨k + 1, h⟩
      omega
    obtain ⟨L, hlim⟩ := convergence_rank_three
      (fun k => R (k + 1)) (shift_legal R hR 1) hr
    exact ⟨L, (tendsto_add_atTop_iff_nat 1).mp hlim⟩

lemma legal_orbit_limit (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hlim : Tendsto R atTop (𝓝 L)) :
    NaturalDomain L ∧ pearson L = L := by
  have htail : ∀ᶠ n in atTop, R n ∈ GC4.K4 := by
    apply eventually_atTop.mpr
    refine ⟨1, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hR.2 k]
    exact FixedPoints.GC4.f_takes_values_k4 (R k) (hR.1 k)
  have hLK : L ∈ GC4.K4 :=
    (FixedPoints.GC4.k4_compact_invariant (R 0)).1.isClosed.mem_of_tendsto hlim htail
  have hnatural : NaturalDomain L := by
    refine ⟨hLK.1.1, hLK.1.2, ?_⟩
    intro heq
    obtain ⟨i, j, _, hij⟩ := hLK.2
    rw [heq] at hij
    norm_num [onesMat] at hij
  have hnext : Tendsto (fun n => R (n + 1)) atTop (𝓝 (pearson L)) :=
    (FixedPoints.GC4.cluster_set_forward_invariant R hR).2.2
      id L strictMono_id hlim
  have hshift : Tendsto (fun n => R (n + 1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  exact ⟨hnatural, tendsto_nhds_unique hnext hshift⟩

theorem solution :
    ∀ (R₀ : Matrix (Fin 4) (Fin 4) ℝ), NaturalDomain R₀ →
  ∃ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (Rlim : Matrix (Fin 4) (Fin 4) ℝ),
    R 0 = R₀ ∧ GC4.IsLegalOrbit R ∧ NaturalDomain Rlim ∧
      pearson Rlim = Rlim ∧ Tendsto R atTop (𝓝 Rlim) := by
  intro R₀ hR₀
  obtain ⟨R, hzero, hstep, hdomain⟩ :=
    (FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).2 R₀ hR₀
  have hlegal : GC4.IsLegalOrbit R := ⟨fun n => (hdomain n).1, hstep⟩
  suffices hconv : ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (𝓝 L) by
    obtain ⟨L, hlim⟩ := hconv
    obtain ⟨hL, hfixed⟩ := legal_orbit_limit R hlegal L hlim
    exact ⟨R, L, hzero, hlegal, hL, hfixed, hlim⟩
  exact convergence_legal R hlegal

end FixedPoints.Proofs.GC4.global_convergence_order_four
