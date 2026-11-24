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
import FixedPoints.GC4ExitDefs
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
import FixedPoints.Cards.GC4.f_takes_values_k4
import FixedPoints.Cards.GC4.k4_compact_invariant
import FixedPoints.Cards.GC4.capture_at_q
import FixedPoints.Cards.GC4.cluster_set_forward_invariant
import FixedPoints.Cards.FPC.complete_classification_dimensions_two_through_four
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
import FixedPoints.Cards.GC4.quadratic_transverse_estimate
import FixedPoints.Cards.GC4.nu_vanishes_rank_at_most_two
import FixedPoints.Cards.FPC.rank_cardinality_continuous_family
import FixedPoints.Cards.CFP.unbalanced_four_dimensional_continuum_fixed_points
import FixedPoints.Cards.CFP.uniform_centered_row_length_bounds
import FixedPoints.Cards.CFP.sum_difference_conic_identity
import FixedPoints.Cards.GC4.rank_cluster_set
import FixedPoints.Cards.CFP.natural_domain_rank_forward_invariance
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.backward_chains_from_first_exits
local instance instFCMat : FirstCountableTopology (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 4 → ℝ))
lemma cluster_subsequence (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : X ∈ clusterSet R) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (R ∘ n) atTop (𝓝 X) := by
  apply MapClusterPt.tendsto_subseq
  rw [mapClusterPt_atTop_iff_forall_mem_closure]
  simpa only [clusterSet, Set.mem_iInter] using hX

lemma first_exit_of_arbitrarily_late_exits
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (K U : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hR : IsLegalOrbit R) (hU : IsOpen U) (hKU : K ⊆ U)
    (hX : ∃ X ∈ clusterSet R, X ∈ K)
    (hexit : ∀ N : ℕ, ∃ k, N ≤ k ∧ R k ∉ U) :
    ∃ L, L ∈ clusterSet R ∧ L ∉ U ∧ IsFirstExitPoint R K U L := by
  classical
  obtain ⟨X, hXcl, hXK⟩ := hX
  obtain ⟨ψ, hψ, hψlim⟩ := cluster_subsequence R X hXcl
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hψlim.eventually (hU.mem_nhds (hKU hXK)))
  let n : ℕ → ℕ := fun j => ψ (j + N)
  have hnmono : StrictMono n := fun a b hab => hψ (Nat.add_lt_add_right hab N)
  have hnlim : Tendsto (fun j => R (n j)) atTop (𝓝 X) :=
    hψlim.comp (tendsto_add_atTop_nat N)
  have hnU : ∀ j, R (n j) ∈ U := fun j => hN (j + N) (Nat.le_add_left N j)
  let e : ℕ → ℕ := fun j => Nat.find (hexit (n j))
  have he : ∀ j, n j < e j ∧ R (e j) ∉ U ∧
      ∀ k, n j ≤ k → k < e j → R k ∈ U := by
    intro j
    have hj := Nat.find_spec (hexit (n j))
    change n j ≤ e j ∧ R (e j) ∉ U at hj
    refine ⟨lt_of_le_of_ne hj.1 ?_, hj.2, ?_⟩
    · intro heq
      exact hj.2 (heq ▸ hnU j)
    · intro k hnk hke
      by_contra hk
      have hmin := Nat.find_min' (hexit (n j)) ⟨hnk, hk⟩
      exact (not_le_of_gt hke) hmin
  have heK : ∀ j, R (e j) ∈ K4 := by
    intro j
    have hpos : 0 < e j := lt_of_le_of_lt (Nat.zero_le _) (he j).1
    have hrec := hR.2 (e j - 1)
    rw [Nat.sub_add_cancel hpos] at hrec
    rw [hrec]
    exact FixedPoints.GC4.f_takes_values_k4 _ (hR.1 _)
  obtain ⟨L, _, φ, hφ, hL⟩ :=
    (FixedPoints.GC4.k4_compact_invariant (R 0)).1.tendsto_subseq heK
  have hnφmono : StrictMono (n ∘ φ) := hnmono.comp hφ
  have heφtop : Tendsto (e ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun j => (he (φ j)).1.le) hnφmono.tendsto_atTop
  refine ⟨L, ?_, ?_, ?_⟩
  · simp only [clusterSet, Set.mem_iInter]
    intro M
    apply mem_closure_of_tendsto hL
    filter_upwards [heφtop.eventually (eventually_ge_atTop M)] with j hj
    exact ⟨e (φ j), hj, rfl⟩
  · exact hU.isClosed_compl.mem_of_tendsto hL
      (Filter.Eventually.of_forall (fun j => (he (φ j)).2.1))
  · refine ⟨n ∘ φ, e ∘ φ, hnφmono, ?_, fun j => he (φ j), hL⟩
    intro W hW hKW
    exact (hnlim.comp hφ.tendsto_atTop).eventually (hW.mem_nhds (hKW hXK))

lemma first_exit_requires_late_exits
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (K U : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (L : Matrix (Fin 4) (Fin 4) ℝ)
    (h : IsFirstExitPoint R K U L) :
    ∀ N : ℕ, ∃ k, N ≤ k ∧ R k ∉ U := by
  obtain ⟨n, e, hn, _, he, _⟩ := h
  intro N
  exact ⟨e N, (hn.id_le N).trans (he N).1.le, (he N).2.1⟩

lemma visits_near_singleton_force_exits
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (S X : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : X ∈ clusterSet R) (hne : X ≠ S) :
    ∃ U : Set (Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen U ∧ S ∈ U ∧
      ∀ W ⊆ U, ∀ N : ℕ, ∃ k, N ≤ k ∧ R k ∉ W := by
  obtain ⟨U, V, hU, hV, hSU, hXV, hdis⟩ := t2_separation hne.symm
  refine ⟨U, hU, hSU, ?_⟩
  intro W hWU N
  have hx : X ∈ closure (R '' Set.Ici N) := by
    exact Set.mem_iInter.mp hX N
  obtain ⟨Y, hYV, k, hkN, rfl⟩ := mem_closure_iff.mp hx V hV hXV
  refine ⟨k, hkN, ?_⟩
  intro hkW
  exact Set.disjoint_left.mp hdis (hWU hkW) hYV

lemma orbit_mem_k4 (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (k : ℕ) (hk : 1 ≤ k) : R k ∈ K4 := by
  have hrec := hR.2 (k - 1)
  rw [Nat.sub_add_cancel hk] at hrec
  rw [hrec]
  exact FixedPoints.GC4.f_takes_values_k4 _ (hR.1 _)

lemma cluster_mem_k4 (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : X ∈ clusterSet R) : X ∈ K4 := by
  obtain ⟨n, hn, hlim⟩ := cluster_subsequence R X hX
  apply (FixedPoints.GC4.k4_compact_invariant (R 0)).1.isClosed.mem_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 1] with j hj
  exact orbit_mem_k4 R hR (n j) (hj.trans (hn.id_le j))

lemma shifted_visits_tendsto_fixed
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (n : ℕ → ℕ) (hn : ∀ j, 1 ≤ n j)
    (X : Matrix (Fin 4) (Fin 4) ℝ) (hXK : X ∈ K4)
    (hfix : pearson X = X) (hlim : Tendsto (fun j => R (n j)) atTop (𝓝 X)) :
    ∀ m, Tendsto (fun j => R (n j + m)) atTop (𝓝 X) := by
  intro m
  induction m with
  | zero => simpa using hlim
  | succ m ih =>
    have hc := ((FixedPoints.GC4.cluster_set_forward_invariant R hR).2.1 X hXK).tendsto
    have hwithin : Tendsto (fun j => R (n j + m)) atTop (𝓝[K4] X) :=
      tendsto_nhdsWithin_iff.mpr ⟨ih, Filter.Eventually.of_forall
        (fun j => orbit_mem_k4 R hR _ (by have := hn j; omega))⟩
    have hh := hc.comp hwithin
    simpa only [Function.comp_def, hfix, ← hR.2, Nat.add_assoc] using hh

lemma backward_chain_of_late_exits
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (K U V : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hR : IsLegalOrbit R) (hU : IsOpen U) (hKU : K ⊆ U)
    (hX : ∃ X ∈ clusterSet R, X ∈ K ∧ pearson X = X)
    (hexit : ∀ N : ℕ, ∃ k, N ≤ k ∧ R k ∉ U)
    (himage : pearson '' (closure U ∩ K4) ⊆ V)
    (hisolate : ∀ Y ∈ K4, Y ∈ V → pearson Y = Y → Y ∈ K) :
    ∃ L : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ m, L m ∈ clusterSet R) ∧
      (∀ m, 1 ≤ m → pearson (L m) = L (m - 1)) ∧
      (∀ m, 1 ≤ m → L m ∈ closure U) ∧
      L 0 ∈ V \ U ∧ pearson (L 0) ≠ L 0 ∧ IsFirstExitPoint R K U (L 0) := by
  classical
  obtain ⟨X, hXcl, hXK, hXfix⟩ := hX
  have hXK4 := cluster_mem_k4 R hR X hXcl
  obtain ⟨ψ, hψ, hψlim⟩ := cluster_subsequence R X hXcl
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hψlim.eventually (hU.mem_nhds (hKU hXK)))
  let n : ℕ → ℕ := fun j => ψ (j + (N + 1))
  have hnmono : StrictMono n := fun a b hab => hψ (Nat.add_lt_add_right hab (N + 1))
  have hnlim : Tendsto (fun j => R (n j)) atTop (𝓝 X) :=
    hψlim.comp (tendsto_add_atTop_nat (N + 1))
  have hnpos : ∀ j, 1 ≤ n j := by
    intro j
    exact (by omega : 1 ≤ j + (N + 1)).trans (hψ.id_le (j + (N + 1)))
  have hnU : ∀ j, R (n j) ∈ U := by
    intro j
    exact hN (j + (N + 1)) (by omega)
  let e : ℕ → ℕ := fun j => Nat.find (hexit (n j))
  have he : ∀ j, n j < e j ∧ R (e j) ∉ U ∧
      ∀ k, n j ≤ k → k < e j → R k ∈ U := by
    intro j
    have hj := Nat.find_spec (hexit (n j))
    change n j ≤ e j ∧ R (e j) ∉ U at hj
    refine ⟨lt_of_le_of_ne hj.1 ?_, hj.2, ?_⟩
    · intro heq
      exact hj.2 (heq ▸ hnU j)
    · intro k hnk hke
      by_contra hk
      have hmin := Nat.find_min' (hexit (n j)) ⟨hnk, hk⟩
      exact (not_le_of_gt hke) hmin
  have hshift := shifted_visits_tendsto_fixed R hR n hnpos X hXK4 hXfix hnlim
  have hstay : ∀ m : ℕ, ∀ᶠ j in atTop, n j + m < e j := by
    intro m
    induction m with
    | zero => exact Filter.Eventually.of_forall (fun j => by simpa using (he j).1)
    | succ m ih =>
      filter_upwards [ih, (hshift (m + 1)).eventually (hU.mem_nhds (hKU hXK))] with j hj hUj
      by_contra hle
      have heq : e j = n j + (m + 1) := by omega
      exact (he j).2.1 (heq ▸ hUj)
  let B : ℕ → ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun j m => R (max 1 (e j - m))
  have hB : ∀ j, B j ∈ {b : ℕ → Matrix (Fin 4) (Fin 4) ℝ | ∀ m, b m ∈ K4} := by
    intro j m
    exact orbit_mem_k4 R hR _ (Nat.le_max_left _ _)
  have hcompact : IsCompact {b : ℕ → Matrix (Fin 4) (Fin 4) ℝ | ∀ m, b m ∈ K4} :=
    isCompact_pi_infinite (fun _ => (FixedPoints.GC4.k4_compact_invariant (R 0)).1)
  obtain ⟨L, hLK4, φ, hφ, hBL⟩ := hcompact.tendsto_subseq hB
  have hnφ : StrictMono (n ∘ φ) := hnmono.comp hφ
  have heφtop : Tendsto (e ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun j => (he (φ j)).1.le) hnφ.tendsto_atTop
  have htimes : ∀ m, Tendsto (fun j => e (φ j) - m) atTop atTop :=
    fun m => (tendsto_sub_atTop_nat m).comp heφtop
  have hL : ∀ m, Tendsto (fun j => R (e (φ j) - m)) atTop (𝓝 (L m)) := by
    intro m
    have hcoord := (tendsto_pi_nhds.mp hBL) m
    apply hcoord.congr'
    filter_upwards [(htimes m).eventually (eventually_ge_atTop 1)] with j hj
    simp only [Function.comp_def, B, max_eq_right hj]
  have hLcl : ∀ m, L m ∈ clusterSet R := by
    intro m
    simp only [clusterSet, Set.mem_iInter]
    intro M
    apply mem_closure_of_tendsto (hL m)
    filter_upwards [(htimes m).eventually (eventually_ge_atTop M)] with j hj
    exact ⟨e (φ j) - m, hj, rfl⟩
  have hLU : ∀ m, 1 ≤ m → L m ∈ closure U := by
    intro m hm
    apply isClosed_closure.mem_of_tendsto (hL m)
    filter_upwards [hφ.tendsto_atTop.eventually (hstay m)] with j hj
    exact subset_closure ((he (φ j)).2.2 _ (by omega) (by omega))
  have hLrec : ∀ m, 1 ≤ m → pearson (L m) = L (m - 1) := by
    intro m hm
    have hcont := ((FixedPoints.GC4.cluster_set_forward_invariant R hR).2.1 (L m) (hLK4 m)).tendsto
    have hw : Tendsto (fun j => R (e (φ j) - m)) atTop (𝓝[K4] (L m)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hL m, ?_⟩
    · have hh := hcont.comp hw
      have heq : (fun j => pearson (R (e (φ j) - m))) =ᶠ[atTop]
          (fun j => R (e (φ j) - (m - 1))) := by
        filter_upwards [heφtop.eventually (eventually_ge_atTop m)] with j hj
        rw [← hR.2]
        congr 1
        dsimp [Function.comp_def] at hj
        omega
      exact tendsto_nhds_unique (hh.congr' heq) (hL (m - 1))
    · filter_upwards [(htimes m).eventually (eventually_ge_atTop 1)] with j hj
      exact orbit_mem_k4 R hR _ hj
  have hL0out : L 0 ∉ U := by
    apply hU.isClosed_compl.mem_of_tendsto (hL 0)
    exact Filter.Eventually.of_forall (fun j => by simpa using (he (φ j)).2.1)
  have hL0V : L 0 ∈ V := by
    have him := himage ⟨L 1, ⟨hLU 1 le_rfl, hLK4 1⟩, rfl⟩
    simpa only [hLrec 1 le_rfl, Nat.sub_self] using him
  refine ⟨L, hLcl, hLrec, hLU, ⟨hL0V, hL0out⟩, ?_, ?_⟩
  · intro hfix
    exact hL0out (hKU (hisolate (L 0) (hLK4 0) hL0V hfix))
  · refine ⟨n ∘ φ, e ∘ φ, hnφ, ?_, fun j => he (φ j), ?_⟩
    · intro W hW hKW
      exact (hnlim.comp hφ.tendsto_atTop).eventually (hW.mem_nhds (hKW hXK))
    · simpa only [Nat.sub_zero, Function.comp_def] using hL 0


lemma choose_exit_neighborhood
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (K : Set (Matrix (Fin 4) (Fin 4) ℝ)) (hK : IsCompact K)
    (hfix : ∀ X ∈ K, pearson X = X)
    (V : Set (Matrix (Fin 4) (Fin 4) ℝ)) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ U₀ : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen U₀ ∧ K ⊆ U₀ ∧
      closure U₀ ⊆ V ∧ pearson '' (closure U₀ ∩ K4) ⊆ V := by
  let B : Set (Matrix (Fin 4) (Fin 4) ℝ) := K4 ∩ pearson ⁻¹' Vᶜ
  have hB : IsClosed B :=
    (FixedPoints.GC4.cluster_set_forward_invariant R hR).2.1.preimage_isClosed_of_isClosed
      (FixedPoints.GC4.k4_compact_invariant (R 0)).1.isClosed hV.isClosed_compl
  have hW : IsOpen (V ∩ Bᶜ) := hV.inter hB.isOpen_compl
  have hKW : K ⊆ V ∩ Bᶜ := by
    intro X hX
    refine ⟨hKV hX, ?_⟩
    intro hbad
    exact hbad.2 (by simpa only [hfix X hX] using hKV hX)
  obtain ⟨U₀, hU₀, hKU₀, hcl⟩ := hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hKW)
  refine ⟨U₀, hU₀, hKU₀, fun X hX => (hcl hX).1, ?_⟩
  rintro Y ⟨X, ⟨hXU, hXK⟩, rfl⟩
  by_contra hbad
  exact (hcl hXU).2 ⟨hXK, hbad⟩


lemma nested_backward_chains
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (K V₀ : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hR : IsLegalOrbit R) (hK : IsCompact K)
    (hfix : ∀ X ∈ K, pearson X = X)
    (hcluster : ∃ X ∈ clusterSet R, X ∈ K)
    (hisolate : ∀ Y ∈ K4, Y ∈ V₀ → pearson Y = Y → Y ∈ K)
    (hexit : ∀ U : Set (Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen U → K ⊆ U → U ⊆ V₀ → ∀ N : ℕ, ∃ k, N ≤ k ∧ R k ∉ U) :
    ∀ V : Set (Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen V → K ⊆ V → V ⊆ V₀ →
      ∃ U₀ : Set (Matrix (Fin 4) (Fin 4) ℝ),
        IsOpen U₀ ∧ K ⊆ U₀ ∧ closure U₀ ⊆ V ∧
        ∀ U : Set (Matrix (Fin 4) (Fin 4) ℝ),
          IsOpen U → K ⊆ U → U ⊆ U₀ →
          U ⊆ V → closure U ⊆ V →
          ∃ L : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
            (∀ m : ℕ, L m ∈ clusterSet R) ∧
            (∀ m : ℕ, 1 ≤ m → pearson (L m) = L (m - 1)) ∧
            (∀ m : ℕ, 1 ≤ m → L m ∈ closure U) ∧
            L 0 ∈ V \ U ∧ pearson (L 0) ≠ L 0 ∧ IsFirstExitPoint R K U (L 0) := by
  intro V hV hKV hVV₀
  obtain ⟨U₀, hU₀, hKU₀, hclU₀, himage⟩ := choose_exit_neighborhood R hR K hK hfix V hV hKV
  refine ⟨U₀, hU₀, hKU₀, hclU₀, ?_⟩
  intro U hU hKU hUU₀ hUV _
  apply backward_chain_of_late_exits R K U V hR hU hKU
  · obtain ⟨X, hXcl, hXK⟩ := hcluster
    exact ⟨X, hXcl, hXK, hfix X hXK⟩
  · exact hexit U hU hKU (hUV.trans hVV₀)
  · apply Set.Subset.trans _ himage
    exact Set.image_mono (Set.inter_subset_inter_left K4 (closure_mono hUU₀))
  · intro Y hYK hYV hYfix
    exact hisolate Y hYK (hVV₀ hYV) hYfix


lemma coupled_root_unique : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
  have h := (FixedPoints.FPC.isolating_intervals_coupled_quartic
    (Polynomial.C 33 * Polynomial.X ^ 4 - Polynomial.C 28 * Polynomial.X ^ 3 +
      Polynomial.C 166 * Polynomial.X ^ 2 - Polynomial.C 28 * Polynomial.X + Polynomial.C 1)
    rfl).2
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using h

lemma fixed_set_iff (R : Matrix (Fin 4) (Fin 4) ℝ) :
    R ∈ FixedPointSet 4 ↔ NaturalDomain R ∧ pearson R = R :=
  FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four.fixed_iff
    (by norm_num) R

lemma compact_fixed_family : IsCompact FPC.A :=
  FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four.compact_A

lemma nonempty_fixed_family : FPC.A.Nonempty := by
  refine ⟨CFP.R 1, 1, by norm_num, Equiv.refl _, ?_⟩
  rfl

lemma fixed_family_fixed (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R ∈ FPC.A) :
    NaturalDomain R ∧ pearson R = R := by
  apply (fixed_set_iff R).mp
  rw [FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four.four_union
    coupled_root_unique]
  exact Or.inl hR

lemma finite_other_fixed_points : (FixedPointSet 4 \ FPC.A).Finite := by
  rw [FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four.four_difference
    coupled_root_unique]
  exact (FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four.finite_part
    coupled_root_unique).1

lemma orb_T_singleton : FPC.Orb FPC.T = {FPC.T} := by
  ext R
  constructor
  · rintro ⟨π, rfl⟩
    apply Set.mem_singleton_iff.mpr
    ext i j
    simp [FPC.T, Matrix.submatrix_apply, Matrix.one_apply, onesMat]
  · rintro rfl
    exact ⟨Equiv.refl _, rfl⟩

lemma isolated_fixed_mem_difference (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : S ∈ isolatedFixedPoints) : S ∈ FixedPointSet 4 \ FPC.A := by
  rw [FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four.four_difference
    coupled_root_unique]
  simp only [FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four.parts,
    List.foldr_cons, List.foldr_nil, Set.mem_union, Set.mem_empty_iff_false, or_false]
  simp only [isolatedFixedPoints, orb_T_singleton, Set.mem_union] at hS
  tauto

lemma isolated_fixed_fixed (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : S ∈ isolatedFixedPoints) : NaturalDomain S ∧ pearson S = S :=
  (fixed_set_iff S).mp (isolated_fixed_mem_difference S hS).1

lemma fixed_family_isolation :
    ∃ V₀ : Set (Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen V₀ ∧ FPC.A ⊆ V₀ ∧
      ∀ X ∈ V₀, NaturalDomain X → pearson X = X → X ∈ FPC.A := by
  refine ⟨(FixedPointSet 4 \ FPC.A)ᶜ, finite_other_fixed_points.isClosed.isOpen_compl, ?_, ?_⟩
  · intro X hX
    exact fun h => h.2 hX
  · intro X hX hdom hfix
    by_contra hnot
    exact hX ⟨(fixed_set_iff X).mpr ⟨hdom, hfix⟩, hnot⟩

lemma isolated_fixed_isolation (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : S ∈ isolatedFixedPoints) :
    ∃ V₀ : Set (Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen V₀ ∧ S ∈ V₀ ∧
      ∀ X ∈ V₀, NaturalDomain X → pearson X = X → X = S := by
  let V₀ := (FPC.A ∪ ((FixedPointSet 4 \ FPC.A) \ {S}))ᶜ
  refine ⟨V₀, (compact_fixed_family.isClosed.union
    finite_other_fixed_points.sdiff.isClosed).isOpen_compl, ?_, ?_⟩
  · simp [V₀, (isolated_fixed_mem_difference S hS).2]
  · intro X hX hdom hfix
    by_contra hne
    apply hX
    by_cases hA : X ∈ FPC.A
    · exact Or.inl hA
    · exact Or.inr ⟨⟨(fixed_set_iff X).mpr ⟨hdom, hfix⟩, hA⟩, hne⟩

lemma target_fixed_properties (K : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hK : K = FPC.A ∨ ∃ S ∈ isolatedFixedPoints, K = {S}) :
    IsCompact K ∧ K.Nonempty ∧ (∀ X ∈ K, NaturalDomain X ∧ pearson X = X) ∧
    ∃ V₀ : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen V₀ ∧ K ⊆ V₀ ∧
      ∀ X ∈ V₀, NaturalDomain X → pearson X = X → X ∈ K := by
  rcases hK with rfl | ⟨S, hS, rfl⟩
  · exact ⟨compact_fixed_family, nonempty_fixed_family, fixed_family_fixed,
      fixed_family_isolation⟩
  · obtain ⟨V₀, hV₀, hSV₀, hiso⟩ := isolated_fixed_isolation S hS
    refine ⟨isCompact_singleton, Set.singleton_nonempty _, ?_, V₀, hV₀, ?_, ?_⟩
    · intro X hX
      rw [Set.mem_singleton_iff.mp hX]
      exact isolated_fixed_fixed S hS
    · exact Set.singleton_subset_iff.mpr hSV₀
    · intro X hX hdom hfix
      exact Set.mem_singleton_iff.mpr (hiso X hX hdom hfix)

lemma nonconvergent_different_cluster (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R)
    (hnonconv : ¬ ∃ X : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (𝓝 X))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ X ∈ clusterSet R, X ≠ S := by
  by_contra hnone
  push Not at hnone
  apply hnonconv
  refine ⟨S, (FixedPoints.GC4.k4_compact_invariant (R 0)).1.tendsto_nhds_of_unique_mapClusterPt
    ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have heq := hR.2 (n - 1)
    rw [Nat.sub_add_cancel hn] at heq
    rw [heq]
    exact FixedPoints.GC4.f_takes_values_k4 _ (hR.1 _)
  · intro X _ hX
    apply hnone X
    rw [mapClusterPt_atTop_iff_forall_mem_closure] at hX
    simpa only [clusterSet, Set.mem_iInter] using hX

lemma nonconvergent_singleton_late_exits
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hnonconv : ¬ ∃ X : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (𝓝 X))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ U : Set (Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen U ∧ S ∈ U ∧
      ∀ W ⊆ U, ∀ N : ℕ, ∃ k, N ≤ k ∧ R k ∉ W := by
  obtain ⟨X, hX, hne⟩ := nonconvergent_different_cluster R hR hnonconv S
  obtain ⟨U, V, hU, hV, hSU, hXV, hdis⟩ := t2_separation hne.symm
  refine ⟨U, hU, hSU, ?_⟩
  intro W hWU N
  have hx : X ∈ closure (R '' Set.Ici N) := by
    exact Set.mem_iInter.mp hX N
  obtain ⟨Y, hYV, k, hkN, rfl⟩ := mem_closure_iff.mp hx V hV hXV
  refine ⟨k, hkN, ?_⟩
  intro hkW
  exact Set.disjoint_left.mp hdis (hWU hkW) hYV


lemma pullback_estimate {E : Type*} [PseudoMetricSpace E]
    (f h : E → E) (S T : Set E) (z : ℕ → E) (v : ℕ → ℝ)
    (A B χ : ℝ) (L : NNReal)
    (hv : ∀ j, 0 ≤ v j) (hB : 0 ≤ B)
    (hcoeff : (L : ℝ) * (B * χ + A) ≤ B)
    (hdecay : ∀ j, v (j + 1) ≤ χ * v j)
    (hz : ∀ j, z j ∈ S) (hfz : ∀ j, f (z j) ∈ S)
    (hinv : ∀ j, h (f (z j)) = z j)
    (hh : Set.MapsTo h S T) (hlip : LipschitzOnWith L h S)
    (hmargin : ∀ j y, y ∈ T → dist y (z j) ≤ B * v j → y ∈ S)
    (herr : ∀ j, dist (z (j + 1)) (f (z j)) ≤ A * v j) :
    ∀ n j, (h^[n]) (z (j + n)) ∈ S ∧
      dist ((h^[n]) (z (j + n))) (z j) ≤ B * v j := by
  intro n
  induction n with
  | zero =>
      intro j
      simpa using And.intro (hz j) (mul_nonneg hB (hv j))
  | succ n ih =>
      intro j
      have hnext := ih (j + 1)
      let y := (h^[n]) (z (j + 1 + n))
      have hy : y ∈ S := hnext.1
      have hdist : dist (h y) (z j) ≤ B * v j := by
        calc
          dist (h y) (z j) = dist (h y) (h (f (z j))) := by rw [hinv]
          _ ≤ (L : ℝ) * dist y (f (z j)) := hlip.dist_le_mul y hy _ (hfz j)
          _ ≤ (L : ℝ) * (dist y (z (j + 1)) + dist (z (j + 1)) (f (z j))) :=
            mul_le_mul_of_nonneg_left (dist_triangle _ _ _) L.coe_nonneg
          _ ≤ (L : ℝ) * (B * v (j + 1) + A * v j) := by gcongr; exact hnext.2; exact herr j
          _ ≤ (L : ℝ) * (B * (χ * v j) + A * v j) := by gcongr; exact hdecay j
          _ = ((L : ℝ) * (B * χ + A)) * v j := by ring
          _ ≤ B * v j := mul_le_mul_of_nonneg_right hcoeff (hv j)
      have heq : (h^[n + 1]) (z (j + (n + 1))) = h y := by
        simp only [Function.iterate_succ_apply', y]
        rw [show j + (n + 1) = j + 1 + n by omega]
      rw [heq]
      exact ⟨hmargin j (h y) (hh hy) hdist, hdist⟩

lemma shadow_orbit_of_pullbacks {E : Type*} [MetricSpace E]
    (f h : E → E) (S : Set E) (z : ℕ → E) (v : ℕ → ℝ) (B : ℝ)
    (hS : IsCompact S) (hf : ContinuousOn f S)
    (hinv : ∀ y ∈ S, f (h y) = y)
    (hpull : ∀ n j, (h^[n]) (z (j + n)) ∈ S ∧
      dist ((h^[n]) (z (j + n))) (z j) ≤ B * v j) :
    ∃ b : ℕ → E, (∀ j, b j ∈ S) ∧
      (∀ j, b (j + 1) = f (b j)) ∧
      ∀ j, dist (b j) (z j) ≤ B * v j := by
  let p : ℕ → ℕ → E := fun N j => (h^[N - j]) (z N)
  have hp : ∀ N j, p N j ∈ S := by
    intro N j
    by_cases hj : j ≤ N
    · simpa only [p, Nat.add_sub_of_le hj] using (hpull (N - j) j).1
    · have hNj : N - j = 0 := by omega
      simpa [p, hNj] using (hpull 0 N).1
  obtain ⟨b, hb, φ, hφ, hlim⟩ :=
    (isCompact_pi_infinite (fun _ : ℕ => hS)).tendsto_subseq hp
  have hjlim : ∀ j, Tendsto (fun N => p (φ N) j) atTop (𝓝 (b j)) :=
    tendsto_pi_nhds.mp hlim
  have hstep : ∀ N j, j < N → f (p N j) = p N (j + 1) := by
    intro N j hj
    have heq : N - j = (N - (j + 1)) + 1 := by omega
    change f ((h^[N - j]) (z N)) = (h^[N - (j + 1)]) (z N)
    rw [heq, Function.iterate_succ_apply']
    exact hinv _ (hp N (j + 1))
  refine ⟨b, hb, ?_, ?_⟩
  · intro j
    have hflim : Tendsto (fun N => f (p (φ N) j)) atTop (𝓝 (f (b j))) :=
      (show Tendsto f (𝓝[S] (b j)) (𝓝 (f (b j))) from hf (b j) (hb j)).comp
        (tendsto_nhdsWithin_iff.mpr
        ⟨hjlim j, Filter.Eventually.of_forall (fun N => hp (φ N) j)⟩)
    apply tendsto_nhds_unique (hjlim (j + 1))
    apply hflim.congr'
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (j + 1))] with N hN
    exact hstep (φ N) j (by omega)
  · intro j
    apply le_of_tendsto ((hjlim j).dist tendsto_const_nhds)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop j)] with N hN
    simpa only [p, Nat.add_sub_of_le hN] using (hpull (φ N - j) j).2

lemma geometric_error_tends_zero (v : ℕ → ℝ) (χ : ℝ)
    (hv : ∀ j, 0 ≤ v j) (hχ : 0 ≤ χ) (hχ1 : χ < 1)
    (hstep : ∀ j, v (j + 1) ≤ χ * v j) :
    Tendsto v atTop (𝓝 0) := by
  have hbound : ∀ j, v j ≤ χ ^ j * v 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        calc
          v (j + 1) ≤ χ * v j := hstep j
          _ ≤ χ * (χ ^ j * v 0) := mul_le_mul_of_nonneg_left ih hχ
          _ = χ ^ (j + 1) * v 0 := by ring
  apply squeeze_zero hv hbound
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hχ hχ1).mul_const (v 0)

local instance instMetricMat : MetricSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (MetricSpace (Fin 4 → Fin 4 → ℝ))

lemma convergence_of_rank_two_shadow
    (R b : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (v : ℕ → ℝ) (C : ℝ)
    (hb : FixedPoints.GC4.IsLegalOrbit b) (hrank : ∀ j, (b j).rank ≤ 2)
    (hv : Tendsto v atTop (𝓝 0))
    (hclose : ∀ j, dist (b j) (R j) ≤ C * v j) :
    ∃ X ∈ FixedPointSet 4, Tendsto R atTop (𝓝 X) := by
  obtain ⟨X, hX, hlim⟩ := FixedPoints.Proofs.GC4.convergence_rank_at_most_two.solution_weak b hb hrank
  refine ⟨X, hX, tendsto_of_tendsto_of_dist hlim ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) hclose (by simpa using hv.const_mul C)


structure ScalarShadowData (U : Set (Matrix (Fin 4) (Fin 4) ℝ)) where
  projection : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ
  inverse : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ
  middle : Set (Matrix (Fin 4) (Fin 4) ℝ)
  carrier : Set (Matrix (Fin 4) (Fin 4) ℝ)
  A : ℝ
  B : ℝ
  C : ℝ
  χ : ℝ
  L : NNReal
  compact_middle : IsCompact middle
  middle_legal : ∀ Y ∈ middle, NaturalDomain Y ∧ Y.rank ≤ 2
  continuous_pearson : ContinuousOn (@pearson 4) middle
  right_inverse : ∀ Y ∈ middle, pearson (inverse Y) = Y
  inverse_carrier : Set.MapsTo inverse middle carrier
  inverse_lipschitz : LipschitzOnWith L inverse middle
  nonneg_B : 0 ≤ B
  nonneg_χ : 0 ≤ χ
  lt_one_χ : χ < 1
  coefficient_bound : (L : ℝ) * (B * χ + A) ≤ B
  projection_middle : ∀ R, R ∈ K4 → R ∈ U → projection R ∈ middle
  image_middle : ∀ R, R ∈ K4 → R ∈ U → pearson (projection R) ∈ middle
  left_inverse : ∀ R, R ∈ K4 → R ∈ U → inverse (pearson (projection R)) = projection R
  error_nonneg : ∀ R, R ∈ K4 → R ∈ U → 0 ≤ nu R
  error_decay : ∀ R, R ∈ K4 → R ∈ U → pearson R ∈ U →
    nu (pearson R) ≤ χ * nu R
  projection_error : ∀ R, R ∈ K4 → R ∈ U → dist (projection R) R ≤ C * nu R
  step_error : ∀ R, R ∈ K4 → R ∈ U → pearson R ∈ U →
    dist (projection (pearson R)) (pearson (projection R)) ≤ A * nu R
  margin : ∀ R, R ∈ K4 → R ∈ U → ∀ Y ∈ carrier,
    dist Y (projection R) ≤ B * nu R → Y ∈ middle

lemma retained_convergence_of_shadow_data_in_k4
    (U : Set (Matrix (Fin 4) (Fin 4) ℝ)) (d : ScalarShadowData U)
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hU : ∀ j, R j ∈ U) (hK4 : ∀ j, R j ∈ K4) :
    ∃ X ∈ FixedPointSet 4, Tendsto R atTop (𝓝 X) := by
  have hv : ∀ j, 0 ≤ nu (R j) := fun j => d.error_nonneg _ (hK4 j) (hU j)
  have hdecay : ∀ j, nu (R (j + 1)) ≤ d.χ * nu (R j) := by
    intro j
    rw [hR.2]
    apply d.error_decay _ (hK4 j) (hU j)
    rw [← hR.2]
    exact hU (j + 1)
  have herr : ∀ j, dist (d.projection (R (j + 1))) (pearson (d.projection (R j))) ≤
      d.A * nu (R j) := by
    intro j
    rw [hR.2]
    apply d.step_error _ (hK4 j) (hU j)
    rw [← hR.2]
    exact hU (j + 1)
  have hpull := pullback_estimate pearson d.inverse d.middle d.carrier
    (fun j => d.projection (R j)) (fun j => nu (R j)) d.A d.B d.χ d.L
    hv d.nonneg_B d.coefficient_bound hdecay
    (fun j => d.projection_middle _ (hK4 j) (hU j))
    (fun j => d.image_middle _ (hK4 j) (hU j))
    (fun j => d.left_inverse _ (hK4 j) (hU j))
    d.inverse_carrier d.inverse_lipschitz
    (fun j => d.margin _ (hK4 j) (hU j)) herr
  obtain ⟨b, hb, hbstep, hbclose⟩ := shadow_orbit_of_pullbacks pearson d.inverse d.middle
    (fun j => d.projection (R j)) (fun j => nu (R j)) d.B
    d.compact_middle d.continuous_pearson d.right_inverse hpull
  apply convergence_of_rank_two_shadow R b (fun j => nu (R j)) (d.B + d.C)
  · exact ⟨fun j => (d.middle_legal _ (hb j)).1, hbstep⟩
  · exact fun j => (d.middle_legal _ (hb j)).2
  · exact geometric_error_tends_zero _ d.χ hv d.nonneg_χ d.lt_one_χ hdecay
  · intro j
    calc
      dist (b j) (R j) ≤ dist (b j) (d.projection (R j)) +
          dist (d.projection (R j)) (R j) := dist_triangle _ _ _
      _ ≤ d.B * nu (R j) + d.C * nu (R j) :=
        add_le_add (hbclose j) (d.projection_error _ (hK4 j) (hU j))
      _ = (d.B + d.C) * nu (R j) := by ring

lemma retained_convergence_of_shadow_data
    (U : Set (Matrix (Fin 4) (Fin 4) ℝ)) (d : ScalarShadowData U)
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hU : ∀ j, R j ∈ U) :
    ∃ X ∈ FixedPointSet 4, Tendsto R atTop (𝓝 X) := by
  have hshift : IsLegalOrbit (fun j => R (j + 1)) :=
    ⟨fun j => hR.1 _, fun j => hR.2 _⟩
  obtain ⟨X, hX, hlim⟩ := retained_convergence_of_shadow_data_in_k4 U d
    (fun j => R (j + 1)) hshift (fun j => hU _)
    (fun j => orbit_mem_k4 R hR _ (by omega))
  exact ⟨X, hX, (tendsto_add_atTop_iff_nat 1).mp hlim⟩

lemma solution_of_scalar_retention
    (hret : ∃ W : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen W ∧ FPC.A ⊆ W ∧
      ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ, IsLegalOrbit R →
        (∀ j, R j ∈ W) → ∃ X, Tendsto R atTop (𝓝 X)) :

    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (K : Set (Matrix (Fin 4) (Fin 4) ℝ)),
  GC4.IsLegalOrbit R →
  (¬ ∃ X : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds X)) →
  (K = FPC.A ∨
    ∃ S ∈ GC4.isolatedFixedPoints, K = {S}) →
  (∃ X ∈ GC4.clusterSet R, X ∈ K) →
  ∃ V₀ : Set (Matrix (Fin 4) (Fin 4) ℝ),
    IsOpen V₀ ∧ K ⊆ V₀ ∧
    ∀ V : Set (Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen V → K ⊆ V → V ⊆ V₀ →
      ∃ U₀ : Set (Matrix (Fin 4) (Fin 4) ℝ),
        IsOpen U₀ ∧ K ⊆ U₀ ∧ closure U₀ ⊆ V ∧
        ∀ U : Set (Matrix (Fin 4) (Fin 4) ℝ),
          IsOpen U → K ⊆ U → U ⊆ U₀ →
          U ⊆ V → closure U ⊆ V →
          ∃ L : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
            (∀ m : ℕ, L m ∈ GC4.clusterSet R) ∧
            (∀ m : ℕ, 1 ≤ m → pearson (L m) = L (m - 1)) ∧
            (∀ m : ℕ, 1 ≤ m → L m ∈ closure U) ∧
            L 0 ∈ V \ U ∧
            pearson (L 0) ≠ L 0 ∧
            GC4.IsFirstExitPoint R K U (L 0) := by
  intro R K hR hnonconv hK hcluster
  obtain ⟨hcompact, _, hfixed, Viso, hViso, hKViso, hiso⟩ := target_fixed_properties K hK
  have hlate : ∃ W : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen W ∧ K ⊆ W ∧
      ∀ U ⊆ W, ∀ N : ℕ, ∃ k, N ≤ k ∧ R k ∉ U := by
    rcases hK with rfl | ⟨S, _, rfl⟩
    · obtain ⟨W, hW, hAW, hretW⟩ := hret
      refine ⟨W, hW, hAW, ?_⟩
      intro U hUW N
      by_contra hnone
      push Not at hnone
      have hshift : IsLegalOrbit (fun j => R (j + N)) := by
        refine ⟨fun j => hR.1 _, ?_⟩
        intro j
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hR.2 (j + N)
      obtain ⟨X, hX⟩ := hretW (fun j => R (j + N)) hshift
        (fun j => hUW (hnone _ (by omega)))
      exact hnonconv ⟨X, (tendsto_add_atTop_iff_nat N).mp hX⟩
    · obtain ⟨W, hW, hSW, hexit⟩ := nonconvergent_singleton_late_exits R hR hnonconv S
      exact ⟨W, hW, Set.singleton_subset_iff.mpr hSW, hexit⟩
  obtain ⟨W, hW, hKW, hlateW⟩ := hlate
  refine ⟨Viso ∩ W, hViso.inter hW, Set.subset_inter hKViso hKW, ?_⟩
  apply nested_backward_chains R K (Viso ∩ W) hR hcompact
    (fun X hX => (hfixed X hX).2) hcluster
  · intro Y hYK hYV hYfix
    apply hiso Y hYV.1 _ hYfix
    refine ⟨hYK.1.1, hYK.1.2, ?_⟩
    obtain ⟨i, j, _, hij⟩ := hYK.2
    intro heq
    rw [heq] at hij
    norm_num [onesMat] at hij
  · intro U _ _ hU
    exact hlateW U (hU.trans Set.inter_subset_right)


local notation "E4" => EuclideanSpace ℝ (Fin 4)
lemma spectral_entry_expansion (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R.PosSemidef) (i j : Fin 4) :
    let h := FixedPoints.Proofs.GC4.quadratic_transverse_estimate.matrix_positive R hR
    let b := h.1.eigenvectorBasis (by simp : Module.finrank ℝ E4 = 4)
    let l := h.1.eigenvalues (by simp : Module.finrank ℝ E4 = 4)
    R i j = ∑ k, l k * b k i * b k j := by
  dsimp only
  let h := FixedPoints.Proofs.GC4.quadratic_transverse_estimate.matrix_positive R hR
  let b := h.1.eigenvectorBasis (by simp : Module.finrank ℝ E4 = 4)
  let l := h.1.eigenvalues (by simp : Module.finrank ℝ E4 = 4)
  have he := congrArg (fun x : E4 => x i)
    (b.sum_repr (toEuclideanLin R (EuclideanSpace.basisFun (Fin 4) ℝ j)))
  have hs : ∀ k, b.repr (toEuclideanLin R (EuclideanSpace.basisFun (Fin 4) ℝ j)) k =
      l k * b k j := by
    intro k
    rw [LinearMap.IsSymmetric.eigenvectorBasis_apply_self_apply]
    simp only [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_basisFun_real]
    rfl
  simp only [hs, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul] at he
  have hr : (toEuclideanLin R (EuclideanSpace.basisFun (Fin 4) ℝ j)) i = R i j := by
    simp [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  rw [hr] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma eigenvector_entry_abs_le_one (b : OrthonormalBasis (Fin 4) ℝ E4)
    (k i : Fin 4) : |b k i| ≤ 1 := by
  have h := PiLp.norm_apply_le (b k) i
  simpa only [Real.norm_eq_abs, b.orthonormal.1 k] using h

lemma rank_two_gram (X : Matrix (Fin 4) (Fin 2) ℝ) :
    (X * Xᵀ).PosSemidef ∧ (X * Xᵀ).rank ≤ 2 := by
  refine ⟨?_, (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)⟩
  simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose X

lemma exists_rank_two_psd_approx (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R.PosSemidef) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
      B.PosSemidef ∧ B.rank ≤ 2 ∧
      ∀ i j, |R i j - B i j| ≤ 2 * GC4.nu R := by
  let h := FixedPoints.Proofs.GC4.quadratic_transverse_estimate.matrix_positive R hR
  let b := h.1.eigenvectorBasis (by simp : Module.finrank ℝ E4 = 4)
  let l := h.1.eigenvalues (by simp : Module.finrank ℝ E4 = 4)
  have hl : ∀ k, 0 ≤ l k := h.nonneg_eigenvalues _
  have hnu : GC4.nu R = l 2 := by
    simp only [GC4.nu, dite_eq_left hR.1, Matrix.IsHermitian.eigenvalues₀]
    rfl
  let X : Matrix (Fin 4) (Fin 2) ℝ := fun i =>
    ![Real.sqrt (l 0) * b 0 i, Real.sqrt (l 1) * b 1 i]
  refine ⟨X * Xᵀ, (rank_two_gram X).1, (rank_two_gram X).2, ?_⟩
  intro i j
  have hb : (X * Xᵀ) i j = l 0 * b 0 i * b 0 j + l 1 * b 1 i * b 1 j := by
    calc
      (X * Xᵀ) i j =
          (Real.sqrt (l 0))^2 * b 0 i * b 0 j +
            (Real.sqrt (l 1))^2 * b 1 i * b 1 j := by
        change (∑ k : Fin 2, X i k * X j k) = _
        simp only [Fin.sum_univ_two]
        dsimp [X]
        ring
      _ = _ := by rw [Real.sq_sqrt (hl 0), Real.sq_sqrt (hl 1)]
  have hr := spectral_entry_expansion R hR i j
  change R i j = ∑ k, l k * b k i * b k j at hr
  rw [Fin.sum_univ_four] at hr
  have htail : R i j - (X * Xᵀ) i j =
      l 2 * b 2 i * b 2 j + l 3 * b 3 i * b 3 j := by rw [hr, hb]; ring
  have hbound (k : Fin 4) (hk : 2 ≤ k) : |l k * b k i * b k j| ≤ l 2 := by
    calc
      |l k * b k i * b k j| = l k * (|b k i| * |b k j|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hl k)]
        ring
      _ ≤ l k * 1 := by
        apply mul_le_mul_of_nonneg_left _ (hl k)
        calc
          |b k i| * |b k j| ≤ 1 * |b k j| :=
            mul_le_mul_of_nonneg_right (eigenvector_entry_abs_le_one b k i) (abs_nonneg _)
          _ ≤ 1 := by simpa only [one_mul] using (eigenvector_entry_abs_le_one b k j)
      _ ≤ l 2 := by simpa only [mul_one] using h.1.eigenvalues_antitone _ hk
  rw [htail, hnu]
  calc
    |l 2 * b 2 i * b 2 j + l 3 * b 3 i * b 3 j| ≤
        |l 2 * b 2 i * b 2 j| + |l 3 * b 3 i * b 3 j| := abs_add_le _ _
    _ ≤ l 2 + l 2 := add_le_add (hbound 2 le_rfl) (hbound 3 (by decide))
    _ = 2 * l 2 := by ring

lemma correlation_entry_abs_bound (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R ∈ CFP.CorrelationMatrices 4) (i j : Fin 4) : |R i j| ≤ 1 := by
  have hs : R j i = R i j := by simpa using hR.1.isHermitian.apply i j
  have hp := hR.1.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hm := hR.1.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, hR.2, hs] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma sqrt_product_near_one {u v δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hu : |u - 1| ≤ δ) (hv : |v - 1| ≤ δ) :
    |Real.sqrt u * Real.sqrt v - 1| ≤ δ := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hm : 0 ≤ 1 - δ := by linarith
  have hlo : (1 - δ)^2 ≤ u * v := by
    rw [pow_two]
    exact mul_le_mul (by linarith : 1 - δ ≤ u) (by linarith : 1 - δ ≤ v) hm hu0
  have hhi : u * v ≤ (1 + δ)^2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith : u ≤ 1 + δ) (by linarith : v ≤ 1 + δ) hv0
      (by linarith : 0 ≤ 1 + δ)
  have hs : (Real.sqrt u * Real.sqrt v)^2 = u * v := by
    rw [mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hv0]
  have hp := mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma normalize_psd_approx (R B : Matrix (Fin 4) (Fin 4) ℝ)
    (hRdiag : ∀ i, R i i = 1) (hB : B.PosSemidef) (hBrank : B.rank ≤ 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hclose : ∀ i j, |R i j - B i j| ≤ δ) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ,
      Q ∈ CFP.CorrelationMatrices 4 ∧ Q.rank ≤ 2 ∧
      ∀ i j, |R i j - Q i j| ≤ 2 * δ := by
  have hbdiag (i : Fin 4) : |B i i - 1| ≤ δ := by
    simpa only [hRdiag i, abs_sub_comm] using hclose i i
  have hbpos (i : Fin 4) : 0 < B i i := by
    have hh := (abs_le.mp (hbdiag i)).1
    linarith
  have hspos (i : Fin 4) : 0 < Real.sqrt (B i i) := Real.sqrt_pos.mpr (hbpos i)
  let d : Fin 4 → ℝ := fun i => (Real.sqrt (B i i))⁻¹
  let Q := diagonal d * B * diagonal d
  have hQpsd : Q.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose] using
      hB.mul_mul_conjTranspose_same (diagonal d)
  have hQdiag (i : Fin 4) : Q i i = 1 := by
    dsimp [Q, d]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp [ne_of_gt (hspos i)]
    nlinarith [Real.sq_sqrt (hbpos i).le]
  have hQcorr : Q ∈ CFP.CorrelationMatrices 4 := ⟨hQpsd, hQdiag⟩
  refine ⟨Q, hQcorr, ?_, ?_⟩
  · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hBrank)
  · intro i j
    have hrecover : B i j = Q i j * (Real.sqrt (B i i) * Real.sqrt (B j j)) := by
      dsimp [Q, d]
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      field_simp [ne_of_gt (hspos i), ne_of_gt (hspos j)]
    have hnorm : |Q i j - B i j| ≤ δ := by
      have hp := sqrt_product_near_one hδ hδ1 (hbdiag i) (hbdiag j)
      rw [hrecover, show Q i j - Q i j * (Real.sqrt (B i i) * Real.sqrt (B j j)) =
        Q i j * (1 - Real.sqrt (B i i) * Real.sqrt (B j j)) by ring, abs_mul]
      calc
        |Q i j| * |1 - Real.sqrt (B i i) * Real.sqrt (B j j)| ≤
            1 * |1 - Real.sqrt (B i i) * Real.sqrt (B j j)| :=
          mul_le_mul_of_nonneg_right (correlation_entry_abs_bound Q hQcorr i j) (abs_nonneg _)
        _ ≤ δ := by simpa only [one_mul, abs_sub_comm] using hp
    calc
      |R i j - Q i j| ≤ |R i j - B i j| + |B i j - Q i j| := abs_sub_le _ _ _
      _ ≤ δ + δ := add_le_add (hclose i j) (by simpa only [abs_sub_comm] using hnorm)
      _ = 2 * δ := by ring

lemma nu_nonneg_of_psd (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R.PosSemidef) : 0 ≤ GC4.nu R := by
  let h := FixedPoints.Proofs.GC4.quadratic_transverse_estimate.matrix_positive R hR
  let l := h.1.eigenvalues (by simp : Module.finrank ℝ E4 = 4)
  have hnu : GC4.nu R = l 2 := by
    simp only [GC4.nu, dite_eq_left hR.1, Matrix.IsHermitian.eigenvalues₀]
    rfl
  rw [hnu]
  exact h.nonneg_eigenvalues _ 2

lemma exists_rank_two_natural_approx (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R ∈ K4) (hsmall : GC4.nu R < 1 / 16) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ,
      NaturalDomain Q ∧ Q.rank ≤ 2 ∧ dist R Q ≤ 4 * GC4.nu R := by
  have hnonneg := nu_nonneg_of_psd R hR.1.1
  obtain ⟨B, hB, hBrank, hclose⟩ := exists_rank_two_psd_approx R hR.1.1
  obtain ⟨Q, hQ, hQrank, hQclose⟩ := normalize_psd_approx R B hR.1.2 hB hBrank
    (2 * GC4.nu R) (by positivity) (by linarith) hclose
  have hbound (i j : Fin 4) : |R i j - Q i j| ≤ 4 * GC4.nu R := by
    nlinarith [hQclose i j]
  have hneq : Q ≠ onesMat 4 := by
    obtain ⟨i, j, _, hij⟩ := hR.2
    intro heq
    have hh := (abs_le.mp (hbound i j)).1
    simp only [heq, onesMat, Matrix.of_apply] at hh
    linarith
  refine ⟨Q, ⟨hQ.1, hQ.2, hneq⟩, hQrank, ?_⟩
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  simpa only [Real.dist_eq] using hbound i j

lemma exists_rank_two_approximation_map :
    ∃ π : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ,
      ∀ R, R ∈ K4 → GC4.nu R < 1 / 16 →
        NaturalDomain (π R) ∧ (π R).rank ≤ 2 ∧ dist R (π R) ≤ 4 * GC4.nu R := by
  classical
  let π : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun R =>
    if h : R ∈ K4 ∧ GC4.nu R < 1 / 16 then
      Classical.choose (exists_rank_two_natural_approx R h.1 h.2) else R
  refine ⟨π, ?_⟩
  intro R hR hsmall
  dsimp [π]
  rw [dite_eq_left ⟨hR, hsmall⟩]
  exact Classical.choose_spec (exists_rank_two_natural_approx R hR hsmall)

lemma rank_two_approximation_commutator
    (π : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (K L : ℝ)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hnu : 0 ≤ GC4.nu R) (hnu1 : GC4.nu R ≤ 1)
    (hclose : dist R (π R) ≤ 4 * GC4.nu R)
    (hcloseF : dist (pearson R) (π (pearson R)) ≤ 4 * GC4.nu (pearson R))
    (hquad : GC4.nu (pearson R) ≤ K * (GC4.nu R)^2)
    (hLip : dist (pearson R) (pearson (π R)) ≤ L * dist R (π R)) :
    dist (π (pearson R)) (pearson (π R)) ≤ 4 * (K + L) * GC4.nu R := by
  have hsq : (GC4.nu R)^2 ≤ GC4.nu R := by nlinarith
  have hquad' : GC4.nu (pearson R) ≤ K * GC4.nu R :=
    hquad.trans (mul_le_mul_of_nonneg_left hsq hK)
  calc
    dist (π (pearson R)) (pearson (π R)) ≤
        dist (π (pearson R)) (pearson R) + dist (pearson R) (pearson (π R)) :=
      dist_triangle _ _ _
    _ ≤ 4 * GC4.nu (pearson R) + L * (4 * GC4.nu R) :=
      add_le_add (by simpa only [dist_comm] using hcloseF)
        (hLip.trans (mul_le_mul_of_nonneg_left hclose hL))
    _ ≤ 4 * (K * GC4.nu R) + L * (4 * GC4.nu R) := by
      linarith
    _ = 4 * (K + L) * GC4.nu R := by ring

lemma exists_rank_two_retraction_map :
    ∃ π : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ R, R ∈ K4 → GC4.nu R < 1 / 16 →
        NaturalDomain (π R) ∧ (π R).rank ≤ 2 ∧ dist R (π R) ≤ 4 * GC4.nu R) ∧
      ∀ R, R ∈ K4 → R.rank ≤ 2 → π R = R := by
  obtain ⟨π, hπ⟩ := exists_rank_two_approximation_map
  refine ⟨π, hπ, ?_⟩
  intro R hR hrank
  have hzero := FixedPoints.GC4.nu_vanishes_rank_at_most_two R hR.1 hrank
  have hh := (hπ R hR (by rw [hzero]; norm_num)).2.2
  rw [hzero, mul_zero] at hh
  exact (dist_le_zero.mp hh).symm


open scoped InnerProductSpace
open FixedPoints.Proofs.GC4.quadratic_transverse_estimate
lemma quadratic_form_entry_bound (M : Matrix (Fin 4) (Fin 4) ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (hM : ∀ i j, |M i j| ≤ ε) (x : Fin 4 → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ 4 * ε * (x ⬝ᵥ x) := by
  have habs : (∑ i, |x i|) ^ 2 ≤ 4 * ∑ i, x i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
      (fun i : Fin 4 => |x i|) (fun _ : Fin 4 => (1 : ℝ))
    simpa only [mul_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one, one_mul, sq_abs, mul_comm] using h
  calc
    x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, x i * M i j * x j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, ∑ j, |x i| * ε * |x j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      calc
        x i * M i j * x j ≤ |x i * M i j * x j| := le_abs_self _
        _ = |x i| * |M i j| * |x j| := by rw [abs_mul, abs_mul]
        _ ≤ |x i| * ε * |x j| := by gcongr; exact hM i j
    _ = ε * (∑ i, |x i|) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, pow_two]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ε * (4 * ∑ i, x i ^ 2) := mul_le_mul_of_nonneg_left habs hε
    _ = 4 * ε * (x ⬝ᵥ x) := by simp only [dotProduct, pow_two]; ring

lemma nu_le_of_rank_two_approx
    (R A : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R.PosSemidef) (hA : A ∈ CFP.CorrelationMatrices 4) (hrank : A.rank ≤ 2)
    (ε : ℝ) (hε : 0 ≤ ε) (hclose : ∀ i j, |R i j - A i j| ≤ ε) :
    nu R ≤ 4 * ε := by
  let TA := toEuclideanLin A
  let TR := toEuclideanLin R
  have ha := matrix_positive A hA.1
  have hr := matrix_positive R hR
  let a := ha.1.eigenvectorBasis dim4
  let b := hr.1.eigenvectorBasis dim4
  have ha2 : ha.1.eigenvalues dim4 2 = 0 := by
    have hv := FixedPoints.GC4.nu_vanishes_rank_at_most_two A hA hrank
    simp only [nu, dite_eq_left hA.1.1, Matrix.IsHermitian.eigenvalues₀] at hv
    convert hv using 1
    congr 1
  have ha3 : ha.1.eigenvalues dim4 3 = 0 :=
    le_antisymm ((ha.1.eigenvalues_antitone dim4 (by decide : (2 : Fin 4) ≤ 3)).trans ha2.le)
      (ha.nonneg_eigenvalues dim4 3)
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi
    ![(innerSL ℝ (a 0)).toLinearMap,
      (innerSL ℝ (a 1)).toLinearMap,
      (innerSL ℝ (b 3)).toLinearMap]
  obtain ⟨x, hx, hL⟩ := dim_kernel L
  have ha0 : a.repr x 0 = 0 := by
    simpa [L, OrthonormalBasis.repr_apply_apply] using congrFun hL 0
  have ha1 : a.repr x 1 = 0 := by
    simpa [L, OrthonormalBasis.repr_apply_apply] using congrFun hL 1
  have hb3 : b.repr x 3 = 0 := by
    simpa [L, OrthonormalBasis.repr_apply_apply] using congrFun hL 2
  have hAzero : ⟪x, TA x⟫_ℝ = 0 := by
    rw [sym_quad _ ha.1]
    change (∑ i, ha.1.eigenvalues dim4 i * (a.repr x i) ^ 2) = 0
    simp only [Fin.sum_univ_four, ha0, ha1, ha2, ha3, zero_pow,
      mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  have hRlower : hr.1.eigenvalues dim4 2 * ‖x‖ ^ 2 ≤ ⟪x, TR x⟫_ℝ := by
    rw [repr_norm b, sym_quad _ hr.1, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ≤ 2
    · exact mul_le_mul_of_nonneg_right (hr.1.eigenvalues_antitone dim4 hi) (sq_nonneg _)
    · have hi3 : i = 3 := by omega
      subst i
      change _ * (b.repr x 3) ^ 2 ≤ _ * (b.repr x 3) ^ 2
      rw [hb3]
      simp
  have hupper : ⟪x, TR x⟫_ℝ ≤ 4 * ε * ‖x‖ ^ 2 := by
    have heq : ⟪x, TR x⟫_ℝ = x.ofLp ⬝ᵥ ((R - A) *ᵥ x.ofLp) := by
      have hz : x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = 0 := by
        simpa [TA, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply,
          dotProduct_comm] using hAzero
      simp only [TR, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply,
        star_trivial, sub_mulVec, dotProduct_sub, hz, sub_zero, dotProduct_comm]
    rw [heq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simpa only [dotProduct, ← pow_two] using
      quadratic_form_entry_bound (R - A) ε hε hclose x.ofLp
  have hν : nu R = hr.1.eigenvalues dim4 2 := by
    simp only [nu, dite_eq_left hR.1, Matrix.IsHermitian.eigenvalues₀]
    congr 1
  rw [hν]
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp
    (hRlower.trans hupper)

lemma scalar_neighborhood_small_nu (ε : ℝ) (hε : 0 < ε) :
    ∃ W : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen W ∧ FPC.A ⊆ W ∧
      ∀ R ∈ W, R.PosSemidef → nu R < ε := by
  let W : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    ⋃ A : FPC.A, ⋂ i : Fin 4, ⋂ j : Fin 4, {R | |R i j - A.val i j| < ε / 8}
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
    apply Set.mem_iInter.mpr
    intro i
    apply Set.mem_iInter.mpr
    intro j
    change |A i j - A i j| < ε / 8
    simp only [sub_self, abs_zero]
    positivity
  · intro R hRW hR
    obtain ⟨A, hA⟩ := Set.mem_iUnion.mp hRW
    have hspec := (FixedPoints.FPC.rank_cardinality_continuous_family (by norm_num)).2 A.val A.property
    have hbound := nu_le_of_rank_two_approx R A.val hR
      ⟨hspec.2.1.1.1, hspec.2.1.1.2.1⟩ hspec.1.le (ε / 8) (by positivity)
      (fun i j => (Set.mem_iInter.mp (Set.mem_iInter.mp hA i) j).le)
    linarith


lemma injective_neighborhood_of_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (K : Set X) (hK : IsCompact K) (hf : Continuous f)
    (hfK : Set.InjOn f K)
    (hlocal : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ Set.InjOn f U := by
  classical
  choose W hWo hWmem hWinj using fun x : K => hlocal x x.property
  let D : Set (X × X) := {p | f p.1 ≠ f p.2}
  let C : Set (X × X) := ⋃ x : K, (W x) ×ˢ (W x)
  have hD : IsOpen D := (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).isOpen_compl
  have hC : IsOpen C := isOpen_iUnion (fun x => (hWo x).prod (hWo x))
  have hKK : K ×ˢ K ⊆ D ∪ C := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x = y
    · subst y
      right
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hWmem ⟨x, hx⟩, hWmem ⟨x, hx⟩⟩
    · left
      exact fun heq => hxy (hfK hx hy heq)
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ := generalized_tube_lemma hK hK (hD.union hC) hKK
  refine ⟨U ∩ V, hU.inter hV, fun x hx => ⟨hKU hx, hKV hx⟩, ?_⟩
  intro x hx y hy heq
  have hpair := hUV (show (x, y) ∈ U ×ˢ V from ⟨hx.1, hy.2⟩)
  rcases hpair with hne | hchart
  · exact False.elim (hne heq)
  · obtain ⟨p, hxp, hyp⟩ := Set.mem_iUnion.mp hchart
    exact hWinj p hxp hyp heq

lemma injective_neighborhood_of_compact_fixed
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : X → X) (K : Set X) (hK : IsCompact K) (hf : Continuous f)
    (hfix : ∀ x ∈ K, f x = x)
    (hlocal : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ Set.InjOn f U := by
  apply injective_neighborhood_of_compact f K hK hf _ hlocal
  intro x hx y hy hxy
  simpa only [hfix x hx, hfix y hy] using hxy


lemma uniform_lipschitz_for_close_pairs_near_compact
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (h : X → Y) (K : Set X) (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ C : NNReal, LipschitzOnWith C h W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∃ C : NNReal, ∃ δ : ℝ,
      0 < δ ∧ ∀ x ∈ V, ∀ y ∈ V, dist x y < δ →
        dist (h x) (h y) ≤ (C : ℝ) * dist x y := by
  classical
  choose W hWo hWmem M hLip using fun x : K => hlocal x x.property
  have hcover : K ⊆ ⋃ x : K, W x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hWmem ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hWo hcover
  have hcover' : K ⊆ ⋃ i : {x : K // x ∈ t}, W i.val := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ε, hε, hεcover⟩ := lebesgue_number_lemma_of_metric hK
    (fun i : {x : K // x ∈ t} => hWo i.val) hcover'
  refine ⟨Metric.thickening (ε / 3) K, Metric.isOpen_thickening, ?_, t.sup M, ε / 3,
    by positivity, ?_⟩
  · exact Metric.self_subset_thickening (by positivity) K
  · intro x hx y _ hxy
    obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨i, hi⟩ := hεcover z hz
    have hxW : x ∈ W i.val := hi (by apply Metric.mem_ball.mpr; linarith)
    have hyW : y ∈ W i.val := by
      apply hi
      apply Metric.mem_ball.mpr
      have htriangle := dist_triangle y x z
      rw [dist_comm y x] at htriangle
      linarith
    exact ((hLip i.val).weaken (Finset.le_sup i.property)).dist_le_mul x hxW y hyW


lemma glue_local_inverses_on_injective_neighborhood
    {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (f : X → X) (K U : Set X) (hK : IsCompact K) (hinj : Set.InjOn f U)
    (hlocal : ∀ x ∈ K, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ g : X → X, ∃ C : NNReal, Set.MapsTo g W U ∧ Set.RightInvOn g f W ∧
        LipschitzOnWith C g W) :
    ∃ h : X → X, ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧
      Set.MapsTo h V U ∧ Set.RightInvOn h f V ∧ Set.LeftInvOn h f U ∧
      ∃ C : NNReal, ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ V, ∀ y ∈ V, dist x y < δ → dist (h x) (h y) ≤ (C : ℝ) * dist x y := by
  classical
  let h : X → X := Function.invFunOn f U
  have hleft : Set.LeftInvOn h f U := hinj.leftInvOn_invFunOn
  choose W hWo hWmem g M hmaps hright hLip using fun x : K => hlocal x x.property
  have hagree : ∀ p : K, ∀ y ∈ W p, h y = g p y := by
    intro p y hy
    calc
      h y = h (f (g p y)) := congrArg h (hright p hy).symm
      _ = g p y := hleft (hmaps p hy)
  have hLipH : ∀ p : K, LipschitzOnWith (M p) h (W p) := by
    intro p
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hagree p x hx, hagree p y hy]
    exact (hLip p).dist_le_mul x hx y hy
  have hlocalH : ∀ x ∈ K, ∃ W' : Set X, IsOpen W' ∧ x ∈ W' ∧
      ∃ C : NNReal, LipschitzOnWith C h W' := by
    intro x hx
    exact ⟨W ⟨x, hx⟩, hWo ⟨x, hx⟩, hWmem ⟨x, hx⟩, M ⟨x, hx⟩, hLipH ⟨x, hx⟩⟩
  obtain ⟨V₀, hV₀, hKV₀, C, δ, hδ, hbound⟩ :=
    uniform_lipschitz_for_close_pairs_near_compact h K hK hlocalH
  let V := V₀ ∩ ⋃ p : K, W p
  have hV : IsOpen V := hV₀.inter (isOpen_iUnion hWo)
  have hKV : K ⊆ V := by
    intro x hx
    exact ⟨hKV₀ hx, Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hWmem ⟨x, hx⟩⟩⟩
  refine ⟨h, V, hV, hKV, ?_, ?_, hleft, C, δ, hδ, ?_⟩
  · intro x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx.2
    rw [hagree p x hp]
    exact hmaps p hp
  · intro x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx.2
    rw [hagree p x hp]
    exact hright p hp
  · intro x hx y hy hxy
    exact hbound x hx.1 y hy.1 hxy


lemma single_inverse_near_compact_fixed_set
    {X : Type*} [MetricSpace X] [Nonempty X]
    (f : X → X) (K : Set X) (hK : IsCompact K) (hf : Continuous f)
    (hfix : ∀ x ∈ K, f x = x)
    (hlocalinj : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U)
    (hlocalinv : ∀ x ∈ K, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ g : X → X, ∃ C : NNReal, g x = x ∧ Set.RightInvOn g f W ∧
        LipschitzOnWith C g W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ Set.InjOn f U ∧
      ∃ h : X → X, ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧
        Set.MapsTo h V U ∧ Set.RightInvOn h f V ∧ Set.LeftInvOn h f U ∧
        ∃ C : NNReal, ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ V, ∀ y ∈ V, dist x y < δ → dist (h x) (h y) ≤ (C : ℝ) * dist x y := by
  obtain ⟨U, hU, hKU, hinj⟩ :=
    injective_neighborhood_of_compact_fixed f K hK hf hfix hlocalinj
  refine ⟨U, hU, hKU, hinj, ?_⟩
  apply glue_local_inverses_on_injective_neighborhood f K U hK hinj
  intro x hx
  obtain ⟨W, hW, hxW, g, C, hgx, hright, hLip⟩ := hlocalinv x hx
  refine ⟨W ∩ g ⁻¹' U, hLip.continuousOn.isOpen_inter_preimage hW hU, ?_,
    g, C, ?_, ?_, hLip.mono Set.inter_subset_left⟩
  · exact ⟨hxW, by change g x ∈ U; rw [hgx]; exact hKU hx⟩
  · intro y hy
    exact hy.2
  · intro y hy
    exact hright hy.1


noncomputable def anchorRows (R : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4) :
    Matrix (Fin 4) (Fin 2) ℝ := fun i =>
  ![R i 0, (R i a - R 0 a * R i 0) / Real.sqrt (1 - (R 0 a) ^ 2)]

lemma anchor_rotation_orthogonal (x y : Fin 2 → ℝ) (r s : ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = r)
    (hs : s ^ 2 = 1 - r ^ 2) (hs0 : s ≠ 0) :
    let O : Matrix (Fin 2) (Fin 2) ℝ := fun i => ![x i, (y i - r * x i) / s]
    Oᵀ * O = 1 := by
  dsimp only
  simp only [dotProduct, Fin.sum_univ_two] at hx hy hxy
  ext i j
  change (∑ k : Fin 2, (![x k, (y k - r * x k) / s] : Fin 2 → ℝ) i *
    (![x k, (y k - r * x k) / s] : Fin 2 → ℝ) j) = if i = j then 1 else 0
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change x 0 * x 0 + x 1 * x 1 = 1
    exact hx
  · change x 0 * ((y 0 - r * x 0) / s) + x 1 * ((y 1 - r * x 1) / s) = 0
    field_simp [hs0]
    nlinarith [congrArg (fun t : ℝ => r * t) hx]
  · change ((y 0 - r * x 0) / s) * x 0 + ((y 1 - r * x 1) / s) * x 1 = 0
    field_simp [hs0]
    nlinarith [congrArg (fun t : ℝ => r * t) hx]
  · change ((y 0 - r * x 0) / s) * ((y 0 - r * x 0) / s) +
      ((y 1 - r * x 1) / s) * ((y 1 - r * x 1) / s) = 1
    field_simp [hs0]
    nlinarith [congrArg (fun t : ℝ => r ^ 2 * t) hx,
      congrArg (fun t : ℝ => 2 * r * t) hxy]

lemma anchor_rows_gram (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R ∈ CFP.CorrelationMatrices 4) (hrank : R.rank ≤ 2)
    (a : Fin 4) (ha : (R 0 a) ^ 2 < 1) :
    AreGramVectors R (anchorRows R a) := by
  obtain ⟨Y, hYgram, hYunit⟩ := FixedPoints.GC4.planar_representation_rank_at_most_two R hR hrank
  have hentry : ∀ i j, Y i ⬝ᵥ Y j = R i j := by
    intro i j
    rw [hYgram]
    rfl
  have hx : Y 0 ⬝ᵥ Y 0 = 1 := (hentry 0 0).trans (hR.2 0)
  have hy : Y a ⬝ᵥ Y a = 1 := (hentry a a).trans (hR.2 a)
  let r := R 0 a
  let s := Real.sqrt (1 - r ^ 2)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by dsimp [r]; linarith)
  have hsq : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by dsimp [r]; linarith)
  let O : Matrix (Fin 2) (Fin 2) ℝ := fun i => ![Y 0 i, (Y a i - r * Y 0 i) / s]
  have hO : Oᵀ * O = 1 := anchor_rotation_orthogonal (Y 0) (Y a) r s hx hy
    (hentry 0 a) hsq hspos.ne'
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hYO : Y * O = anchorRows R a := by
    ext i j
    fin_cases j
    · change (∑ k, Y i k * Y 0 k) = R i 0
      exact hentry i 0
    · change (∑ k, Y i k * ((Y a k - r * Y 0 k) / s)) =
        (R i a - r * R i 0) / s
      rw [show (∑ k, Y i k * ((Y a k - r * Y 0 k) / s)) =
          ((Y i ⬝ᵥ Y a) - r * (Y i ⬝ᵥ Y 0)) / s by
        simp only [dotProduct, Fin.sum_univ_two]; ring]
      rw [hentry, hentry]
  have hgram : R = anchorRows R a * (anchorRows R a)ᵀ := by
    rw [← hYO, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O, hO',
      Matrix.one_mul, ← hYgram]
  refine ⟨hgram, ?_⟩
  intro i
  have hd := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i) hgram
  simpa only [hR.2 i, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] using hd.symm


local instance instNormedGroupMat : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → ℝ))
noncomputable local instance instNormedSpaceMat : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → ℝ))

lemma contDiffAt_pearson_positive_rows (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : ∀ i, 0 < rowLen R i) : ContDiffAt ℝ 1 (@pearson 4) R := by
  have hs (k : Fin 4) : ContDiff ℝ 1 (fun M : Matrix (Fin 4) (Fin 4) ℝ => rowLenSq M k) := by
    unfold rowLenSq
    simp only [Matrix.mul_apply]
    fun_prop
  have hd (k : Fin 4) : ContDiffAt ℝ 1 (fun M : Matrix (Fin 4) (Fin 4) ℝ => (rowLen M k)⁻¹) R :=
    ((hs k).contDiffAt.sqrt (Real.sqrt_pos.mp (hR k)).ne').inv (hR k).ne'
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal]
  apply ContDiffAt.mul
  · apply ContDiffAt.mul (hd i)
    simp only [Matrix.mul_apply]
    fun_prop
  · exact hd j

lemma locally_lipschitz_pearson (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : NaturalDomain R) :
    ∃ W : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen W ∧ R ∈ W ∧
      ∃ C : NNReal, LipschitzOnWith C (@pearson 4) W := by
  have hd := contDiffAt_pearson_positive_rows R
    (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR)
  obtain ⟨C, W, hW, hLip⟩ := hd.exists_lipschitzOnWith
  obtain ⟨V, hVW, hV, hRV⟩ := mem_nhds_iff.mp hW
  exact ⟨V, hV, hRV, C, hLip.mono hVW⟩


noncomputable def planarAngleDen (a b d θ : ℝ) : ℝ :=
  a * Real.cos θ ^ 2 + 2 * b * Real.cos θ * Real.sin θ + d * Real.sin θ ^ 2 +
    Real.sqrt (a * d - b ^ 2)

noncomputable def planarAngleNum (a b d θ : ℝ) : ℝ :=
  (d - a) * Real.sin θ * Real.cos θ + b * (Real.cos θ ^ 2 - Real.sin θ ^ 2)

noncomputable def planarAngleStep (a b d θ : ℝ) : ℝ :=
  θ + Real.arctan (planarAngleNum a b d θ / planarAngleDen a b d θ)

noncomputable def angleRows (θ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  fun i => ![Real.cos (θ i), Real.sin (θ i)]

noncomputable def angleGram (θ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  angleRows θ * (angleRows θ)ᵀ

noncomputable def planarScatterRoot (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a + Real.sqrt (a * d - b ^ 2), b; b, d + Real.sqrt (a * d - b ^ 2)]

lemma planarAngleDen_pos (a b d θ : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    0 < planarAngleDen a b d θ := by
  have hq : 0 ≤ a * Real.cos θ ^ 2 + 2 * b * Real.cos θ * Real.sin θ + d * Real.sin θ ^ 2 := by
    apply nonneg_of_mul_nonneg_right (a := a) _ ha
    have heq : a * (a * Real.cos θ ^ 2 + 2 * b * Real.cos θ * Real.sin θ + d * Real.sin θ ^ 2) =
        (a * Real.cos θ + b * Real.sin θ)^2 + (a * d - b^2) * Real.sin θ ^ 2 := by ring
    rw [heq]
    positivity
  exact add_pos_of_nonneg_of_pos hq (Real.sqrt_pos.mpr hdet)

lemma planarScatterRoot_mul_transpose (a b d : ℝ) (hdet : 0 ≤ a * d - b ^ 2) :
    planarScatterRoot a b d * (planarScatterRoot a b d)ᵀ =
      (a + d + 2 * Real.sqrt (a * d - b ^ 2)) • (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hs := Real.sq_sqrt hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarScatterRoot, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

lemma planarAngleStep_row (a b d θ : ℝ) (hden : 0 < planarAngleDen a b d θ) :
    ![Real.cos (planarAngleStep a b d θ), Real.sin (planarAngleStep a b d θ)] =
      (Real.cos (Real.arctan (planarAngleNum a b d θ / planarAngleDen a b d θ)) /
        planarAngleDen a b d θ) •
        (![Real.cos θ, Real.sin θ] ᵥ* planarScatterRoot a b d) := by
  let n := planarAngleNum a b d θ
  let q := planarAngleDen a b d θ
  have hsin : Real.sin (Real.arctan (n / q)) = (n / q) * Real.cos (Real.arctan (n / q)) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  have hunit := Real.cos_sq_add_sin_sq θ
  have hx : q * Real.cos θ - n * Real.sin θ =
      Real.cos θ * (a + Real.sqrt (a * d - b^2)) + Real.sin θ * b := by
    dsimp [q, n, planarAngleDen, planarAngleNum]
    linear_combination (a * Real.cos θ + b * Real.sin θ) * hunit
  have hy : q * Real.sin θ + n * Real.cos θ =
      Real.cos θ * b + Real.sin θ * (d + Real.sqrt (a * d - b^2)) := by
    dsimp [q, n, planarAngleDen, planarAngleNum]
    linear_combination (b * Real.cos θ + d * Real.sin θ) * hunit
  have hq : q ≠ 0 := ne_of_gt hden
  ext i
  fin_cases i
  · change Real.cos (θ + Real.arctan (n / q)) = _
    rw [Real.cos_add, hsin]
    simp only [Pi.smul_apply, smul_eq_mul, planarScatterRoot, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change Real.cos θ * Real.cos (Real.arctan (n / q)) -
      Real.sin θ * (n / q * Real.cos (Real.arctan (n / q))) =
      Real.cos (Real.arctan (n / q)) / q *
        (Real.cos θ * (a + Real.sqrt (a * d - b^2)) + Real.sin θ * b)
    rw [← hx]
    field_simp [hq]
  · change Real.sin (θ + Real.arctan (n / q)) = _
    rw [Real.sin_add, hsin]
    simp only [Pi.smul_apply, smul_eq_mul, planarScatterRoot, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change Real.sin θ * Real.cos (Real.arctan (n / q)) +
      Real.cos θ * (n / q * Real.cos (Real.arctan (n / q))) =
      Real.cos (Real.arctan (n / q)) / q *
        (Real.cos θ * b + Real.sin θ * (d + Real.sqrt (a * d - b^2)))
    rw [← hy]
    field_simp [hq]

lemma pearson_eq_of_positive_gram_normalization
    (R G : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (α : Fin 4 → ℝ)
    (hc : 0 < c) (hα : ∀ i, 0 < α i) (hdiag : ∀ i, G i i = 1)
    (hG : ∀ i j, G i j = c * α i * α j * (R * H 4 * R) i j) :
    pearson R = G := by
  have hs : ∀ i, (rowLen R i)⁻¹ = Real.sqrt c * α i := by
    intro i
    have hi : c * α i * α i * (R * H 4 * R) i i = 1 := by
      rw [← hG i i, hdiag i]
    have hcoeff : 0 < c * α i * α i := mul_pos (mul_pos hc (hα i)) (hα i)
    have hq : 0 < (R * H 4 * R) i i := by
      have hp : 0 < (c * α i * α i) * (R * H 4 * R) i i := by rw [hi]; norm_num
      exact pos_of_mul_pos_right hp hcoeff.le
    have hroot : (rowLen R i)^2 = (R * H 4 * R) i i := Real.sq_sqrt hq.le
    have hcroot : (Real.sqrt c)^2 = c := Real.sq_sqrt hc.le
    have heq : (Real.sqrt c * α i * rowLen R i)^2 = 1 := by
      rw [mul_pow, mul_pow, hroot, hcroot]
      nlinarith [hi]
    have hpos : 0 ≤ Real.sqrt c * α i * rowLen R i := by
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg c) (hα i).le) (Real.sqrt_nonneg _)
    have hone : Real.sqrt c * α i * rowLen R i = 1 := by nlinarith
    exact inv_eq_of_mul_eq_one_left hone
  ext i j
  simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul, hs]
  rw [hG i j]
  linear_combination α i * α j * (R * H 4 * R) i j * (Real.sq_sqrt hc.le)

lemma angleGram_diag (θ : Fin 4 → ℝ) (i : Fin 4) : angleGram θ i i = 1 := by
  change ∑ k : Fin 2, angleRows θ i k * angleRows θ i k = 1
  simp [angleRows, Fin.sum_univ_two, ← pow_two, Real.cos_sq_add_sin_sq]

lemma pearson_eq_of_angle_rows_transform
    (θ φ : Fin 4 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ) (α : Fin 4 → ℝ) (hc : 0 < c) (hα : ∀ i, 0 < α i)
    (hrows : angleRows φ = diagonal α * (angleRows θ * M))
    (hM : M * Mᵀ = c • gramScatter (angleRows θ)) :
    pearson (angleGram θ) = angleGram φ := by
  have hmiddle : (angleRows θ * M) * (angleRows θ * M)ᵀ =
      c • (angleGram θ * H 4 * angleGram θ) := by
    rw [Matrix.transpose_mul]
    calc
      angleRows θ * M * (Mᵀ * (angleRows θ)ᵀ) =
          angleRows θ * (M * Mᵀ) * (angleRows θ)ᵀ := by simp only [Matrix.mul_assoc]
      _ = c • (angleRows θ * gramScatter (angleRows θ) * (angleRows θ)ᵀ) := by
        rw [hM]
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by
        congr 1
        simp only [angleGram, gramScatter, Matrix.mul_assoc]
  have hgram : angleGram φ =
      c • (diagonal α * (angleGram θ * H 4 * angleGram θ) * diagonal α) := by
    unfold angleGram
    rw [hrows, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      diagonal α * (angleRows θ * M) * ((angleRows θ * M)ᵀ * diagonal α) =
          diagonal α * ((angleRows θ * M) * (angleRows θ * M)ᵀ) * diagonal α := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hmiddle]
        simp only [Matrix.mul_smul, Matrix.smul_mul, angleGram]
  apply pearson_eq_of_positive_gram_normalization (angleGram θ) (angleGram φ) c α hc hα
    (angleGram_diag φ)
  intro i j
  rw [hgram]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

lemma planarAngleStep_gram_pearson
    (θ : Fin 4 → ℝ) (a b d : ℝ)
    (hscatter : gramScatter (angleRows θ) = !![a, b; b, d])
    (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    angleGram (fun i => planarAngleStep a b d (θ i)) = pearson (angleGram θ) := by
  let α : Fin 4 → ℝ := fun i =>
    Real.cos (Real.arctan (planarAngleNum a b d (θ i) / planarAngleDen a b d (θ i))) /
      planarAngleDen a b d (θ i)
  have hα (i : Fin 4) : 0 < α i :=
    div_pos (Real.cos_arctan_pos _) (planarAngleDen_pos a b d (θ i) ha hdet)
  have hd : 0 < d := by
    have had : 0 < a * d := by nlinarith [sq_nonneg b]
    exact pos_of_mul_pos_right had ha.le
  have hc : 0 < a + d + 2 * Real.sqrt (a * d - b ^ 2) := by
    have hs := Real.sqrt_nonneg (a * d - b ^ 2)
    linarith
  apply Eq.symm
  apply pearson_eq_of_angle_rows_transform θ (fun i => planarAngleStep a b d (θ i))
    (planarScatterRoot a b d) (a + d + 2 * Real.sqrt (a * d - b ^ 2)) α hc hα
  · ext i j
    have hrow := congrFun (planarAngleStep_row a b d (θ i)
      (planarAngleDen_pos a b d (θ i) ha hdet)) j
    rw [Matrix.diagonal_mul]
    simpa only [angleRows, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, α] using hrow
  · rw [hscatter]
    exact planarScatterRoot_mul_transpose a b d hdet.le

lemma angleGram_entry (θ : Fin 4 → ℝ) (i j : Fin 4) :
    angleGram θ i j = Real.cos (θ i - θ j) := by
  change (∑ k : Fin 2, angleRows θ i k * angleRows θ j k) = _
  simp [angleRows, Fin.sum_univ_two, Real.cos_sub]

lemma angleRows_scatter_formula (θ : Fin 4 → ℝ) :
    gramScatter (angleRows θ) =
      !![(∑ i, Real.cos (θ i)^2) - (∑ i, Real.cos (θ i))^2 * (1/4),
        (∑ i, Real.cos (θ i) * Real.sin (θ i)) -
          (∑ i, Real.cos (θ i)) * (∑ i, Real.sin (θ i)) * (1/4);
        (∑ i, Real.cos (θ i) * Real.sin (θ i)) -
          (∑ i, Real.cos (θ i)) * (∑ i, Real.sin (θ i)) * (1/4),
        (∑ i, Real.sin (θ i)^2) - (∑ i, Real.sin (θ i))^2 * (1/4)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramScatter, angleRows, H, onesMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma angleGram_correlation (θ : Fin 4 → ℝ) :
    angleGram θ ∈ CFP.CorrelationMatrices 4 := by
  refine ⟨?_, angleGram_diag θ⟩
  simpa only [angleGram, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (angleRows θ)

lemma angleGram_rank_le_two (θ : Fin 4 → ℝ) : (angleGram θ).rank ≤ 2 :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

lemma angleGram_continuous : Continuous angleGram := by
  unfold angleGram angleRows
  fun_prop

lemma pearson_ones_four : pearson (onesMat 4) = 0 := by
  have hzero : onesMat 4 * H 4 * onesMat 4 = 0 := by
    ext i j
    norm_num [Matrix.mul_apply, H, onesMat, Fin.sum_univ_four, Matrix.one_apply]
  simp only [pearson, hzero, Matrix.mul_zero, Matrix.zero_mul]

lemma angleGram_natural_of_scatter
    (θ : Fin 4 → ℝ) (a b d : ℝ)
    (hscatter : gramScatter (angleRows θ) = !![a, b; b, d])
    (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) : NaturalDomain (angleGram θ) := by
  refine ⟨(angleGram_correlation θ).1, angleGram_diag θ, ?_⟩
  intro hones
  have heq := planarAngleStep_gram_pearson θ a b d hscatter ha hdet
  rw [hones, pearson_ones_four] at heq
  have hdiag := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) heq
  simp only [angleGram_diag, Matrix.zero_apply, one_ne_zero] at hdiag

lemma angleGram_add_const (θ : Fin 4 → ℝ) (r : ℝ) :
    angleGram (fun i => θ i + r) = angleGram θ := by
  ext i j
  rw [angleGram_entry, angleGram_entry]
  congr 1
  ring


open scoped NNReal
section Coercivity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_lower_id_add_nonnegative_add_small
    (H P : E →L[ℝ] E) (q : ℝ)
    (hH : ∀ x, 0 ≤ inner ℝ x (H x))
    (hP : ∀ x, ‖P x‖ ≤ q * ‖x‖) (x : E) :
    (1 - q) * ‖x‖ ≤ ‖x + H x + P x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinner := real_inner_le_norm x (x + H x + P x)
  simp only [inner_add_right, real_inner_self_eq_norm_sq] at hinner
  have hlow := neg_le_of_abs_le (abs_real_inner_le_norm x (P x))
  have hbound := mul_le_mul_of_nonneg_left (hP x) (norm_nonneg x)
  apply le_of_mul_le_mul_left (a := ‖x‖) _ hxpos
  nlinarith [hH x]

lemma injective_id_add_nonnegative_add_small
    (H P : E →L[ℝ] E) (q : ℝ) (hq : q < 1)
    (hH : ∀ x, 0 ≤ inner ℝ x (H x))
    (hP : ∀ x, ‖P x‖ ≤ q * ‖x‖) :
    Function.Injective ((ContinuousLinearMap.id ℝ E + H + P) : E → E) := by
  apply (LinearMap.ker_eq_bot
    (f := (ContinuousLinearMap.id ℝ E + H + P).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change x + H x + P x = 0 at hx
  have hi := congrArg (fun y => inner ℝ x y) hx
  simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at hi
  have hlow := neg_le_of_abs_le (abs_real_inner_le_norm x (P x))
  have hbound := mul_le_mul_of_nonneg_left (hP x) (norm_nonneg x)
  have hxzero : ‖x‖ = 0 := by
    by_contra hn
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero hn
    have hgap : 0 < (1 - q) * ‖x‖ ^ 2 := mul_pos (sub_pos.mpr hq) hpos
    nlinarith [hH x]
  exact norm_eq_zero.mp hxzero


lemma injective_angle_derivative_small_perturbation
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F]
    (B : F →L[ℝ] E) (C₁ : E →L[ℝ] F) (t c : ℝ)
    (ht : |t| ≤ 1 / 3) (hc : 16 / 9 ≤ c)
    (hB : ‖B‖ ≤ 2) (hC : ‖C₁‖ ≤ 2) :
    Function.Injective ((ContinuousLinearMap.id ℝ E +
      (2 * c)⁻¹ • (B.comp B.adjoint) +
      (-(t / (2 * c))) • (B.comp C₁)) : E → E) := by
  have hcpos : 0 < 2 * c := by linarith
  have htbound : |t / (2 * c)| ≤ 3 / 32 := by
    rw [abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos]
    nlinarith
  apply injective_id_add_nonnegative_add_small
    ((2 * c)⁻¹ • (B.comp B.adjoint))
    ((-(t / (2 * c))) • (B.comp C₁)) (3 / 8) (by norm_num)
  · intro x
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      real_inner_smul_right]
    have hinner : inner ℝ x (B (B.adjoint x)) = ‖B.adjoint x‖ ^ 2 := by
      simpa only [ContinuousLinearMap.adjoint_adjoint, real_inner_self_eq_norm_sq]
        using B.adjoint.adjoint_inner_right x (B.adjoint x)
    rw [hinner]
    positivity
  · intro x
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      norm_smul, Real.norm_eq_abs, abs_neg]
    calc
      |t / (2 * c)| * ‖B (C₁ x)‖ ≤ (3 / 32) * (2 * (2 * ‖x‖)) := by
        apply mul_le_mul htbound ?_ (norm_nonneg _) (by norm_num)
        calc
          ‖B (C₁ x)‖ ≤ ‖B‖ * ‖C₁ x‖ := B.le_opNorm _
          _ ≤ 2 * (2 * ‖x‖) := by
            apply mul_le_mul hB ?_ (norm_nonneg _) (by norm_num)
            calc
              ‖C₁ x‖ ≤ ‖C₁‖ * ‖x‖ := C₁.le_opNorm _
              _ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg x)
      _ = (3 / 8) * ‖x‖ := by ring

end Coercivity

section FourAngles

noncomputable def fourRowInnerMap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 4 → E) : E →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => innerSL ℝ (v i)))

lemma fourRowInnerMap_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 4 → E) (x : E) (i : Fin 4) :
    fourRowInnerMap v x i = inner ℝ (v i) x := rfl

lemma norm_fourRowInnerMap_le_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 4 → E) (hv : ∀ i, ‖v i‖ ≤ 1) : ‖fourRowInnerMap v‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have hs : ‖fourRowInnerMap v x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin 4, (fourRowInnerMap v x i) ^ 2 ≤ ∑ _i : Fin 4, ‖x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [fourRowInnerMap_apply]
        have hp : |inner ℝ (v i) x| ≤ ‖x‖ :=
          (abs_real_inner_le_norm _ _).trans
            (by simpa using mul_le_mul_of_nonneg_right (hv i) (norm_nonneg x))
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mpr hp
      _ = 4 * ‖x‖ ^ 2 := by simp
  nlinarith [norm_nonneg (fourRowInnerMap v x), norm_nonneg x]

noncomputable def angleUnitVector (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

lemma norm_angleUnitVector (θ : ℝ) : ‖angleUnitVector θ‖ = 1 := by
  have hs : ‖angleUnitVector θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [angleUnitVector, Fin.sum_univ_two]
  nlinarith [norm_nonneg (angleUnitVector θ)]

noncomputable def angleDerivative (θ : Fin 4 → ℝ) (t c : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let B := fourRowInnerMap (fun i => angleUnitVector (2 * θ i))
  let C₁ := (fourRowInnerMap (fun i => angleUnitVector (θ i))).adjoint
  ContinuousLinearMap.id ℝ _ + (2 * c)⁻¹ • (B.comp B.adjoint) +
    (-(t / (2 * c))) • (B.comp C₁)

lemma angleDerivative_injective (θ : Fin 4 → ℝ) (t c : ℝ)
    (ht : |t| ≤ 1 / 3) (hc : 16 / 9 ≤ c) :
    Function.Injective (angleDerivative θ t c) := by
  apply injective_angle_derivative_small_perturbation _ _ t c ht hc
  · exact norm_fourRowInnerMap_le_two _ (fun i => (norm_angleUnitVector _).le)
  · rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_fourRowInnerMap_le_two _ (fun i => (norm_angleUnitVector _).le)

lemma scalar_scatter_lower_bound (t : ℝ) (ht : |t| ≤ 1 / 3) :
    16 / 9 ≤ 2 * (1 - t ^ 2) := by
  have hs : t ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 1 / 3)).mpr ht
  nlinarith

lemma angleDerivative_injective_scalar (θ : Fin 4 → ℝ) (t : ℝ)
    (ht : |t| ≤ 1 / 3) :
    Function.Injective (angleDerivative θ t (2 * (1 - t ^ 2))) :=
  angleDerivative_injective θ t _ ht (scalar_scatter_lower_bound t ht)

lemma scalar_family_centroid_bound (u : ℝ) (hu : u ∈ Set.Icc (1 / 3 : ℝ) 1) :
    |(u - (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3) / 2| ≤ 1 / 3 := by
  have hroot_lower : 4 * u - 2 ≤ Real.sqrt (12 - 8 * u ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have hm : 0 ≤ (1 - u) * (3 * u + 1) :=
      mul_nonneg (by linarith [hu.2]) (by linarith [hu.1])
    nlinarith
  have hroot_upper : Real.sqrt (12 - 8 * u ^ 2) ≤ 4 * u + 2 := by
    apply (Real.sqrt_le_left (by linarith [hu.1] : 0 ≤ 4 * u + 2)).mpr
    have hm : 0 ≤ (3 * u - 1) * (u + 1) :=
      mul_nonneg (by linarith [hu.1]) (by linarith [hu.1])
    nlinarith
  apply abs_le.mpr
  constructor <;> linarith

end FourAngles

section ScalarAngleDifferential

noncomputable def scalarAngleStep (a b d g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x + Real.arctan
    (((d x - a x) * Real.sin (g x) * Real.cos (g x) +
        b x * (Real.cos (g x) ^ 2 - Real.sin (g x) ^ 2)) /
      (a x * Real.cos (g x) ^ 2 + 2 * b x * Real.cos (g x) * Real.sin (g x) +
        d x * Real.sin (g x) ^ 2 + Real.sqrt (a x * d x - b x ^ 2)))

lemma scalar_angle_step_hasStrictFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b d g : E → ℝ) (a' b' d' g' : E →L[ℝ] ℝ) (x : E) (c : ℝ)
    (ha : HasStrictFDerivAt a a' x) (hb : HasStrictFDerivAt b b' x)
    (hd : HasStrictFDerivAt d d' x) (hg : HasStrictFDerivAt g g' x)
    (ha0 : a x = c) (hb0 : b x = 0) (hd0 : d x = c) (hc : 0 < c) :
    HasStrictFDerivAt
      (fun y => g y + Real.arctan
        (((d y - a y) * Real.sin (g y) * Real.cos (g y) +
            b y * (Real.cos (g y) ^ 2 - Real.sin (g y) ^ 2)) /
          (a y * Real.cos (g y) ^ 2 + 2 * b y * Real.cos (g y) * Real.sin (g y) +
            d y * Real.sin (g y) ^ 2 + Real.sqrt (a y * d y - b y ^ 2))))
      (g' + (2 * c)⁻¹ •
        ((Real.sin (g x) * Real.cos (g x)) • (d' - a') +
          (Real.cos (g x) ^ 2 - Real.sin (g x) ^ 2) • b')) x := by
  let N : E → ℝ := fun y => (d y - a y) * Real.sin (g y) * Real.cos (g y) +
    b y * (Real.cos (g y) ^ 2 - Real.sin (g y) ^ 2)
  let D : E → ℝ := fun y =>
    a y * Real.cos (g y) ^ 2 + 2 * b y * Real.cos (g y) * Real.sin (g y) +
      d y * Real.sin (g y) ^ 2 + Real.sqrt (a y * d y - b y ^ 2)
  let N' : E →L[ℝ] ℝ :=
    (Real.sin (g x) * Real.cos (g x)) • (d' - a') +
      (Real.cos (g x) ^ 2 - Real.sin (g x) ^ 2) • b'
  have hN : HasStrictFDerivAt N N' x := by
    convert (((hd.sub ha).mul hg.sin).mul hg.cos).add
      (hb.mul ((hg.cos.pow 2).sub (hg.sin.pow 2))) using 1
    ext y
    simp [N', ha0, hb0, hd0, mul_comm, mul_assoc]
  have hN0 : N x = 0 := by simp [N, ha0, hb0, hd0]
  have hdet : a x * d x - b x ^ 2 ≠ 0 := by
    rw [ha0, hb0, hd0]
    simpa using mul_ne_zero hc.ne' hc.ne'
  have hD := ((ha.mul (hg.cos.pow 2)).add
      ((((hasStrictFDerivAt_const (2 : ℝ) x).mul hb).mul hg.cos).mul hg.sin)).add
        (hd.mul (hg.sin.pow 2)) |>.add (((ha.mul hd).sub (hb.pow 2)).sqrt hdet)
  have hD0 : D x = 2 * c := by
    dsimp [D]
    rw [ha0, hb0, hd0]
    have hs : Real.sqrt (c * c - (0 : ℝ) ^ 2) = c := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, ← sq]
        using Real.sqrt_sq hc.le
    rw [hs]
    nlinarith [Real.sin_sq_add_cos_sq (g x)]
  have hDne : D x ≠ 0 := by rw [hD0]; positivity
  have hInv := (hasStrictDerivAt_inv hDne).comp_hasStrictFDerivAt x hD
  have hQuot : HasStrictFDerivAt (fun y => N y / D y) ((2 * c)⁻¹ • N') x := by
    convert hN.mul hInv using 1
    · rfl
    · simp [hN0, hD0]
  have hAtan : HasStrictFDerivAt (fun y => Real.arctan (N y / D y))
      ((2 * c)⁻¹ • N') x := by
    simpa only [hN0, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      div_one, one_smul] using hQuot.arctan
  exact hg.add hAtan

abbrev Angles := EuclideanSpace ℝ (Fin 4)

noncomputable def angleCoord (i : Fin 4) : Angles →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

noncomputable def angleLinear (w : Fin 4 → ℝ) : Angles →L[ℝ] ℝ :=
  ∑ i, w i • angleCoord i

lemma angleLinear_apply (w : Fin 4 → ℝ) (x : Angles) :
    angleLinear w x = ∑ i, w i * x i := by
  simp [angleLinear, angleCoord]

noncomputable def angleScatterA (θ : Angles) : ℝ :=
  (∑ i, Real.cos (θ i) ^ 2) - (∑ i, Real.cos (θ i)) ^ 2 * (1 / 4)

noncomputable def angleScatterB (θ : Angles) : ℝ :=
  (∑ i, Real.cos (θ i) * Real.sin (θ i)) -
    (∑ i, Real.cos (θ i)) * (∑ i, Real.sin (θ i)) * (1 / 4)

noncomputable def angleScatterD (θ : Angles) : ℝ :=
  (∑ i, Real.sin (θ i) ^ 2) - (∑ i, Real.sin (θ i)) ^ 2 * (1 / 4)

lemma angleScatterA_hasStrictFDerivAt (θ : Angles) (t : ℝ)
    (hμ : ∑ i, Real.cos (θ i) = 4 * t) :
    HasStrictFDerivAt angleScatterA
      (angleLinear (fun i => -2 * Real.sin (θ i) * Real.cos (θ i) +
        2 * t * Real.sin (θ i))) θ := by
  have hcos (i : Fin 4) := (angleCoord i).hasStrictFDerivAt.cos (x := θ)
  have hsum := HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hcos i)
  have hsum2 := HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hcos i).pow 2)
  convert hsum2.sub ((hsum.pow 2).mul_const (1 / 4 : ℝ)) using 1
  · rfl
  · ext x
    simp only [angleLinear_apply, _root_.sub_apply, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, angleCoord, PiLp.proj_apply, hμ]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma angleScatterD_hasStrictFDerivAt (θ : Angles)
    (hμ : ∑ i, Real.sin (θ i) = 0) :
    HasStrictFDerivAt angleScatterD
      (angleLinear (fun i => 2 * Real.sin (θ i) * Real.cos (θ i))) θ := by
  have hsin (i : Fin 4) := (angleCoord i).hasStrictFDerivAt.sin (x := θ)
  have hsum := HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hsin i)
  have hsum2 := HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hsin i).pow 2)
  convert hsum2.sub ((hsum.pow 2).mul_const (1 / 4 : ℝ)) using 1
  · rfl
  · ext x
    simp [angleLinear, angleCoord, hμ, smul_smul]

lemma angleScatterB_hasStrictFDerivAt (θ : Angles) (t : ℝ)
    (hμc : ∑ i, Real.cos (θ i) = 4 * t) (hμs : ∑ i, Real.sin (θ i) = 0) :
    HasStrictFDerivAt angleScatterB
      (angleLinear (fun i => Real.cos (θ i) ^ 2 - Real.sin (θ i) ^ 2 -
        t * Real.cos (θ i))) θ := by
  have hcos (i : Fin 4) := (angleCoord i).hasStrictFDerivAt.cos (x := θ)
  have hsin (i : Fin 4) := (angleCoord i).hasStrictFDerivAt.sin (x := θ)
  have hsumc := HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hcos i)
  have hsums := HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hsin i)
  have hsumcs := HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hcos i).mul (hsin i))
  convert hsumcs.sub ((hsumc.mul hsums).mul_const (1 / 4 : ℝ)) using 1
  · rfl
  · ext x
    simp only [angleLinear_apply, _root_.sub_apply, _root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, angleCoord, PiLp.proj_apply, hμc, hμs,
      zero_mul, add_zero]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

noncomputable def actualAngleMap (θ : Angles) : Angles :=
  WithLp.toLp 2 (fun i => θ i + Real.arctan
    (((angleScatterD θ - angleScatterA θ) * Real.sin (θ i) * Real.cos (θ i) +
        angleScatterB θ * (Real.cos (θ i) ^ 2 - Real.sin (θ i) ^ 2)) /
      (angleScatterA θ * Real.cos (θ i) ^ 2 +
        2 * angleScatterB θ * Real.cos (θ i) * Real.sin (θ i) +
        angleScatterD θ * Real.sin (θ i) ^ 2 +
        Real.sqrt (angleScatterA θ * angleScatterD θ - angleScatterB θ ^ 2))))

noncomputable def actualAngleDifferential (θ : Angles) (t c : ℝ) : Angles →L[ℝ] Angles :=
  let a' := angleLinear (fun i => -2 * Real.sin (θ i) * Real.cos (θ i) + 2 * t * Real.sin (θ i))
  let b' := angleLinear (fun i => Real.cos (θ i) ^ 2 - Real.sin (θ i) ^ 2 - t * Real.cos (θ i))
  let d' := angleLinear (fun i => 2 * Real.sin (θ i) * Real.cos (θ i))
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => angleCoord i + (2 * c)⁻¹ •
      ((Real.sin (θ i) * Real.cos (θ i)) • (d' - a') +
        (Real.cos (θ i) ^ 2 - Real.sin (θ i) ^ 2) • b')))

lemma actualAngleMap_hasStrictFDerivAt_aux (θ : Angles) (t c : ℝ)
    (hμc : ∑ i, Real.cos (θ i) = 4 * t) (hμs : ∑ i, Real.sin (θ i) = 0)
    (hA : angleScatterA θ = c) (hB : angleScatterB θ = 0)
    (hD : angleScatterD θ = c) (hc : 0 < c) :
    HasStrictFDerivAt actualAngleMap (actualAngleDifferential θ t c) θ := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.hasStrictFDerivAt.comp θ
  apply hasStrictFDerivAt_pi.mpr
  intro i
  exact scalar_angle_step_hasStrictFDerivAt angleScatterA angleScatterB angleScatterD
    (angleCoord i) _ _ _ _ θ c (angleScatterA_hasStrictFDerivAt θ t hμc)
      (angleScatterB_hasStrictFDerivAt θ t hμc hμs)
      (angleScatterD_hasStrictFDerivAt θ hμs) (angleCoord i).hasStrictFDerivAt hA hB hD hc

lemma fourRowInnerMap_adjoint_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : Fin 4 → E) (x : E) (z : Angles) :
    inner ℝ x ((fourRowInnerMap v).adjoint z) = ∑ i, inner ℝ (v i) x * z i := by
  rw [(fourRowInnerMap v).adjoint_inner_right]
  simp [PiLp.inner_apply, fourRowInnerMap_apply, real_inner_comm, mul_comm]

lemma actualAngleDifferential_eq (θ : Angles) (t c : ℝ) :
    actualAngleDifferential θ t c = angleDerivative θ t c := by
  ext x i
  simp only [actualAngleDifferential, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.coe_symm_continuousLinearEquiv,
    PiLp.toLp_apply, ContinuousLinearMap.pi_apply, _root_.add_apply,
    _root_.smul_apply, _root_.sub_apply, smul_eq_mul, angleCoord,
    PiLp.proj_apply, angleLinear_apply]
  simp only [angleDerivative, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fourRowInnerMap_apply,
    fourRowInnerMap_adjoint_inner]
  simp only [angleUnitVector, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.inner_apply,
    Real.sin_two_mul, Real.cos_two_mul']
  simp only [div_eq_mul_inv, mul_add, mul_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma actualAngleMap_hasStrictFDerivAt (θ : Angles) (t c : ℝ)
    (hμc : ∑ i, Real.cos (θ i) = 4 * t) (hμs : ∑ i, Real.sin (θ i) = 0)
    (hA : angleScatterA θ = c) (hB : angleScatterB θ = 0)
    (hD : angleScatterD θ = c) (hc : 0 < c) :
    HasStrictFDerivAt actualAngleMap (angleDerivative θ t c) θ := by
  rw [← actualAngleDifferential_eq]
  exact actualAngleMap_hasStrictFDerivAt_aux θ t c hμc hμs hA hB hD hc

noncomputable def angleOnes : Angles := WithLp.toLp 2 (fun _ => 1)

lemma actualAngleMap_fixed_of_scalar (θ : Angles) (c : ℝ)
    (hA : angleScatterA θ = c) (hB : angleScatterB θ = 0)
    (hD : angleScatterD θ = c) : actualAngleMap θ = θ := by
  ext i
  simp [actualAngleMap, hA, hB, hD]

lemma angleDerivative_angleOnes (θ : Angles) (t c : ℝ)
    (hμc : ∑ i, Real.cos (θ i) = 4 * t) (hμs : ∑ i, Real.sin (θ i) = 0)
    (hA : angleScatterA θ = c) (hB : angleScatterB θ = 0)
    (hD : angleScatterD θ = c) :
    angleDerivative θ t c angleOnes = angleOnes := by
  have hcross : (∑ i, Real.sin (θ i) * Real.cos (θ i)) = 0 := by
    unfold angleScatterB at hB
    simpa [hμs, mul_comm] using hB
  have hsquares : (∑ i, Real.cos (θ i) ^ 2) - (∑ i, Real.sin (θ i) ^ 2) = 4 * t ^ 2 := by
    unfold angleScatterA at hA
    unfold angleScatterD at hD
    rw [hμc] at hA
    rw [hμs] at hD
    nlinarith
  have hda : angleLinear (fun i => -2 * Real.sin (θ i) * Real.cos (θ i) +
      2 * t * Real.sin (θ i)) angleOnes = 0 := by
    rw [angleLinear_apply]
    simp only [angleOnes, PiLp.toLp_apply, mul_one, Finset.sum_add_distrib]
    simp only [mul_assoc, ← Finset.mul_sum, hcross, hμs, mul_zero, add_zero]
  have hdd : angleLinear (fun i => 2 * Real.sin (θ i) * Real.cos (θ i)) angleOnes = 0 := by
    rw [angleLinear_apply]
    simp only [angleOnes, PiLp.toLp_apply, mul_one, mul_assoc, ← Finset.mul_sum,
      hcross, mul_zero]
  have hdb : angleLinear (fun i => Real.cos (θ i) ^ 2 - Real.sin (θ i) ^ 2 -
      t * Real.cos (θ i)) angleOnes = 0 := by
    rw [angleLinear_apply]
    simp only [angleOnes, PiLp.toLp_apply, mul_one, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hμc, hsquares]
    ring
  rw [← actualAngleDifferential_eq]
  ext i
  simp only [actualAngleDifferential, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.coe_symm_continuousLinearEquiv,
    PiLp.toLp_apply, ContinuousLinearMap.pi_apply, _root_.add_apply,
    _root_.smul_apply, _root_.sub_apply, smul_eq_mul, hda, hdb, hdd,
    sub_self, mul_zero, add_zero, angleCoord, PiLp.proj_apply]

lemma gauge_derivative_kernel_zero (D : Angles →L[ℝ] Angles)
    (hD : Function.Injective D) (hOne : D angleOnes = angleOnes)
    (x : Angles) (hx0 : x 0 = 0) (hx : ∀ i, D x i = D x 0) : x = 0 := by
  have hDx : D x = D ((D x 0) • angleOnes) := by
    rw [map_smul, hOne]
    ext i
    simpa [angleOnes] using hx i
  have he := hD hDx
  have hzero : D x 0 = 0 := by
    have hz := congrArg (fun y : Angles => y 0) he
    simpa [angleOnes, hx0] using hz.symm
  simpa [hzero] using he

lemma gauge_angle_derivative_kernel_zero (θ : Angles) (t c : ℝ)
    (hμc : ∑ i, Real.cos (θ i) = 4 * t) (hμs : ∑ i, Real.sin (θ i) = 0)
    (hA : angleScatterA θ = c) (hB : angleScatterB θ = 0)
    (hD : angleScatterD θ = c) (ht : |t| ≤ 1 / 3) (hc : 16 / 9 ≤ c)
    (x : Angles) (hx0 : x 0 = 0)
    (hx : ∀ i, angleDerivative θ t c x i = angleDerivative θ t c x 0) : x = 0 :=
  gauge_derivative_kernel_zero _ (angleDerivative_injective θ t c ht hc)
    (angleDerivative_angleOnes θ t c hμc hμs hA hB hD) x hx0 hx

abbrev GaugeAngles := EuclideanSpace ℝ (Fin 3)

noncomputable def angleInsertZero : GaugeAngles →L[ℝ] Angles :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cases 0 (fun i => PiLp.proj 2 (fun _ : Fin 3 => ℝ) i)))

noncomputable def angleInsert (r : ℝ) (x : GaugeAngles) : Angles :=
  WithLp.toLp 2 (Fin.cases r (fun i => x i))

noncomputable def angleGauge : Angles →L[ℝ] GaugeAngles :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => angleCoord i.succ - angleCoord 0))

lemma angleInsertZero_zero (x : GaugeAngles) : angleInsertZero x 0 = 0 := rfl
lemma angleInsertZero_succ (x : GaugeAngles) (i : Fin 3) : angleInsertZero x i.succ = x i := rfl
lemma angleGauge_apply (x : Angles) (i : Fin 3) : angleGauge x i = x i.succ - x 0 := rfl

lemma gauge_composed_derivative_injective (D : Angles →L[ℝ] Angles)
    (hD : Function.Injective D) (hOne : D angleOnes = angleOnes) :
    Function.Injective (angleGauge.comp (D.comp angleInsertZero)) := by
  apply (LinearMap.ker_eq_bot
    (f := (angleGauge.comp (D.comp angleInsertZero)).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hz : angleInsertZero x = 0 := by
    apply gauge_derivative_kernel_zero D hD hOne _ (angleInsertZero_zero x)
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    have hj := congrArg (fun y : GaugeAngles => y j) hx
    change (D (angleInsertZero x)) j.succ - (D (angleInsertZero x)) 0 = 0 at hj
    exact sub_eq_zero.mp hj
  ext i
  have hi := congrArg (fun y : Angles => y i.succ) hz
  exact hi

lemma angleInsert_hasStrictFDerivAt (r : ℝ) (x : GaugeAngles) :
    HasStrictFDerivAt (angleInsert r) angleInsertZero x := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.hasStrictFDerivAt.comp x
  apply hasStrictFDerivAt_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hasStrictFDerivAt_const r x
  · exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j).hasStrictFDerivAt

noncomputable def gaugeActualAngleMap (r : ℝ) (x : GaugeAngles) : GaugeAngles :=
  angleGauge (actualAngleMap (angleInsert r x)) + WithLp.toLp 2 (fun _ => r)

lemma gaugeActualAngleMap_fixed_of_scalar (r : ℝ) (x : GaugeAngles) (c : ℝ)
    (hA : angleScatterA (angleInsert r x) = c)
    (hB : angleScatterB (angleInsert r x) = 0)
    (hD : angleScatterD (angleInsert r x) = c) :
    gaugeActualAngleMap r x = x := by
  rw [gaugeActualAngleMap, actualAngleMap_fixed_of_scalar _ c hA hB hD]
  ext i
  simp [angleGauge_apply, angleInsert]

lemma gaugeActualAngleMap_hasStrictFDerivAt (r : ℝ) (x : GaugeAngles) (t c : ℝ)
    (hμc : ∑ i, Real.cos (angleInsert r x i) = 4 * t)
    (hμs : ∑ i, Real.sin (angleInsert r x i) = 0)
    (hA : angleScatterA (angleInsert r x) = c)
    (hB : angleScatterB (angleInsert r x) = 0)
    (hD : angleScatterD (angleInsert r x) = c) (hc : 0 < c) :
    HasStrictFDerivAt (gaugeActualAngleMap r)
      (angleGauge.comp ((angleDerivative (angleInsert r x) t c).comp angleInsertZero)) x := by
  have h := angleGauge.hasStrictFDerivAt.comp x
    ((actualAngleMap_hasStrictFDerivAt (angleInsert r x) t c hμc hμs hA hB hD hc).comp x
      (angleInsert_hasStrictFDerivAt r x))
  convert h.add (hasStrictFDerivAt_const (WithLp.toLp 2 (fun _ : Fin 3 => r)) x) using 1
  · rfl
  · simp only [add_zero]

end ScalarAngleDifferential

section LocalInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma local_lipschitz_inverse_of_strict_derivative
    (f : E → E) (a : E) (e : E ≃L[ℝ] E)
    (hf : HasStrictFDerivAt f (e : E →L[ℝ] E) a) :
    ∃ (h : E → E) (U V : Set E) (L : ℝ≥0),
      IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ f a ∈ V ∧
      (∀ x ∈ U, h (f x) = x) ∧
      (∀ y ∈ V, f (h y) = y) ∧ LipschitzOnWith L h V := by
  obtain ⟨L, W, hW, hLip⟩ := hf.to_localInverse.exists_lipschitzOnWith
  obtain ⟨V, hVW, hVo, haV⟩ := mem_nhds_iff.mp (inter_mem hW hf.eventually_right_inverse)
  obtain ⟨U, hUsub, hUo, haU⟩ := mem_nhds_iff.mp hf.eventually_left_inverse
  refine ⟨hf.localInverse f e a, U, V, L, hUo, haU, hVo, haV, ?_, ?_, ?_⟩
  · exact fun x hx => hUsub hx
  · exact fun y hy => (hVW hy).2
  · exact hLip.mono (fun y hy => (hVW hy).1)

lemma local_lipschitz_inverse_of_injective_strict_derivative
    [FiniteDimensional ℝ E]
    (f : E → E) (a : E) (D : E →L[ℝ] E)
    (hf : HasStrictFDerivAt f D a) (hD : Function.Injective D) :
    ∃ (h : E → E) (U V : Set E) (L : ℝ≥0),
      IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ f a ∈ V ∧
      (∀ x ∈ U, h (f x) = x) ∧
      (∀ y ∈ V, f (h y) = y) ∧ LipschitzOnWith L h V := by
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hD).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = D := by
    ext x
    rfl
  exact local_lipschitz_inverse_of_strict_derivative f a e (he.symm ▸ hf)

lemma angle_map_local_lipschitz_inverse
    (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (θ : EuclideanSpace ℝ (Fin 4)) (t : ℝ) (ht : |t| ≤ 1 / 3)
    (hf : HasStrictFDerivAt f (angleDerivative θ t (2 * (1 - t ^ 2))) θ) :
    ∃ (h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (U V : Set (EuclideanSpace ℝ (Fin 4))) (L : ℝ≥0),
      IsOpen U ∧ θ ∈ U ∧ IsOpen V ∧ f θ ∈ V ∧
      (∀ x ∈ U, h (f x) = x) ∧
      (∀ y ∈ V, f (h y) = y) ∧ LipschitzOnWith L h V :=
  local_lipschitz_inverse_of_injective_strict_derivative f θ _ hf
    (angleDerivative_injective_scalar θ t ht)

lemma actualAngleMap_local_lipschitz_inverse (θ : Angles) (t c : ℝ)
    (hμc : ∑ i, Real.cos (θ i) = 4 * t) (hμs : ∑ i, Real.sin (θ i) = 0)
    (hA : angleScatterA θ = c) (hB : angleScatterB θ = 0)
    (hD : angleScatterD θ = c) (ht : |t| ≤ 1 / 3) (hc : 16 / 9 ≤ c) :
    ∃ (h : Angles → Angles) (U V : Set Angles) (L : ℝ≥0),
      IsOpen U ∧ θ ∈ U ∧ IsOpen V ∧ actualAngleMap θ ∈ V ∧
      (∀ x ∈ U, h (actualAngleMap x) = x) ∧
      (∀ y ∈ V, actualAngleMap (h y) = y) ∧ LipschitzOnWith L h V :=
  local_lipschitz_inverse_of_injective_strict_derivative actualAngleMap θ _
    (actualAngleMap_hasStrictFDerivAt θ t c hμc hμs hA hB hD (by linarith))
    (angleDerivative_injective θ t c ht hc)

lemma gaugeActualAngleMap_local_lipschitz_inverse
    (r : ℝ) (x : GaugeAngles) (t c : ℝ)
    (hμc : ∑ i, Real.cos (angleInsert r x i) = 4 * t)
    (hμs : ∑ i, Real.sin (angleInsert r x i) = 0)
    (hA : angleScatterA (angleInsert r x) = c)
    (hB : angleScatterB (angleInsert r x) = 0)
    (hD : angleScatterD (angleInsert r x) = c) (ht : |t| ≤ 1 / 3) (hc : 16 / 9 ≤ c) :
    ∃ (h : GaugeAngles → GaugeAngles) (U V : Set GaugeAngles) (L : ℝ≥0),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ gaugeActualAngleMap r x ∈ V ∧
      (∀ y ∈ U, h (gaugeActualAngleMap r y) = y) ∧
      (∀ z ∈ V, gaugeActualAngleMap r (h z) = z) ∧ LipschitzOnWith L h V :=
  local_lipschitz_inverse_of_injective_strict_derivative (gaugeActualAngleMap r) x _
    (gaugeActualAngleMap_hasStrictFDerivAt r x t c hμc hμs hA hB hD (by linarith))
    (gauge_composed_derivative_injective _
      (angleDerivative_injective (angleInsert r x) t c ht hc)
      (angleDerivative_angleOnes (angleInsert r x) t c hμc hμs hA hB hD))

end LocalInverse


open Set
lemma compact_middle_of_closed_carrier
    {E : Type*} [MetricSpace E] [LocallyCompactSpace E]
    (K F T O : Set E) (hK : IsCompact K) (hF : IsClosed F)
    (hKF : K ⊆ F) (hTF : T ⊆ F) (hO : IsOpen O) (hKO : K ⊆ O)
    (hlegal : F ∩ O ⊆ T) :
    ∃ S : Set E, IsCompact S ∧ S ⊆ T ∧ S ⊆ O ∧ K ⊆ S ∧
      ∃ r : ℝ, 0 < r ∧ T ∩ Metric.thickening r K ⊆ S := by
  obtain ⟨r₁, hr₁, hc₁⟩ := hK.exists_isCompact_cthickening
  obtain ⟨r₂, hr₂, hc₂⟩ := hK.exists_cthickening_subset_open hO hKO
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hcompact : IsCompact (Metric.cthickening r K) :=
    hc₁.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_left _ _) K)
  have hsub : Metric.cthickening r K ⊆ O :=
    (Metric.cthickening_mono (min_le_right _ _) K).trans hc₂
  refine ⟨F ∩ Metric.cthickening r K,
    hcompact.of_isClosed_subset (hF.inter Metric.isClosed_cthickening) Set.inter_subset_right,
    ?_, fun x hx => hsub hx.2, ?_, r, hr, ?_⟩
  · intro x hx
    exact hlegal ⟨hx.1, hsub hx.2⟩
  · intro x hx
    exact ⟨hKF hx, Metric.self_subset_cthickening K hx⟩
  · intro x hx
    exact ⟨hTF hx.1, Metric.thickening_subset_cthickening r K hx.2⟩

lemma shadow_coefficients (L : NNReal) (A : ℝ) (hA : 0 ≤ A) :
    ∃ B χ : ℝ, 0 ≤ B ∧ 0 < χ ∧ χ < 1 ∧
      (L : ℝ) * (B * χ + A) ≤ B := by
  let χ : ℝ := 1 / (2 * ((L : ℝ) + 1))
  let B : ℝ := 2 * (L : ℝ) * A
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hχ : 0 < χ := by dsimp [χ]; positivity
  have hχbound : (2 * ((L : ℝ) + 1)) * χ = 1 := by
    dsimp [χ]
    field_simp
  have hLχ : (L : ℝ) * χ < 1 / 2 := by nlinarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, χ, hB, hχ, by nlinarith, ?_⟩
  calc
    (L : ℝ) * (B * χ + A) = B * ((L : ℝ) * χ) + (L : ℝ) * A := by ring
    _ ≤ B * (1 / 2) + (L : ℝ) * A :=
      add_le_add (mul_le_mul_of_nonneg_left hLχ.le hB) le_rfl
    _ = B := by dsimp [B]; ring

structure QuantitativeTubeControls
    {E : Type*} [MetricSpace E]
    (f π : E → E) (v : E → ℝ) (D T S O U : Set E)
    (A B C χ : ℝ) (L : NNReal) : Prop where
  subset_outer : U ⊆ O
  nonneg_B : 0 ≤ B
  positive_χ : 0 < χ
  lt_one_χ : χ < 1
  coefficient_bound : (L : ℝ) * (B * χ + A) ≤ B
  projection_carrier : ∀ R ∈ D, R ∈ U → π R ∈ T
  projection_outer : ∀ R ∈ D, R ∈ U → π R ∈ O
  projection_middle : ∀ R ∈ D, R ∈ U → π R ∈ S
  image_middle : ∀ R ∈ D, R ∈ U → f (π R) ∈ S
  error_nonneg : ∀ R ∈ D, R ∈ U → 0 ≤ v R
  error_decay : ∀ R ∈ D, R ∈ U → f R ∈ U → v (f R) ≤ χ * v R
  projection_error : ∀ R ∈ D, R ∈ U → dist (π R) R ≤ C * v R
  step_error : ∀ R ∈ D, R ∈ U → f R ∈ U →
    dist (π (f R)) (f (π R)) ≤ A * v R
  margin : ∀ R ∈ D, R ∈ U → ∀ Y ∈ T,
    dist Y (π R) ≤ B * v R → Y ∈ S

lemma quantitative_tube_controls
    {E : Type*} [MetricSpace E]
    (f π : E → E) (v : E → ℝ) (K D T S O : Set E)
    (hK : IsCompact K) (hKT : K ⊆ T) (hO : IsOpen O) (hKO : K ⊆ O)
    (hfix : ∀ x ∈ K, f x = x)
    (hDforward : Set.MapsTo f D D) (hTforward : Set.MapsTo f T T)
    (C Q : ℝ) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (L M : NNReal)
    (hfLip : LipschitzOnWith M f ((D ∪ T) ∩ O))
    (hprojection : ∀ R ∈ D, R ∈ O → π R ∈ T)
    (hnonneg : ∀ R ∈ D, R ∈ O → 0 ≤ v R)
    (herror : ∀ R ∈ D, R ∈ O → dist (π R) R ≤ C * v R)
    (hquadratic : ∀ R ∈ D, R ∈ O → v (f R) ≤ Q * (v R) ^ 2)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ W : Set E,
      IsOpen W ∧ K ⊆ W ∧ ∀ R ∈ D, R ∈ W → v R < ε)
    (r : ℝ) (hr : 0 < r) (htube : T ∩ Metric.thickening r K ⊆ S) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ∃ B χ : ℝ,
      QuantitativeTubeControls f π v D T S O U (C * ((M : ℝ) + 1)) B C χ L := by
  classical
  let A : ℝ := C * ((M : ℝ) + 1)
  have hM : 0 ≤ (M : ℝ) := M.coe_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨B, χ, hB, hχ, hχone, hcoef⟩ := shadow_coefficients L A hA
  obtain ⟨ρ, hρ, hρO⟩ := hK.exists_thickening_subset_open hO hKO
  obtain ⟨a, ha, habound⟩ := exists_pos_mul_lt (lt_min hr hρ) (2 * (M : ℝ) + 4)
  have har : (2 * (M : ℝ) + 4) * a < r := habound.trans_le (min_le_left _ _)
  have haρ : (2 * (M : ℝ) + 4) * a < ρ := habound.trans_le (min_le_right _ _)
  have h2aρ : 2 * a < ρ := by nlinarith [mul_nonneg hM ha.le]
  have h3ar : 3 * a < r := by nlinarith [mul_nonneg hM ha.le]
  have h2Mar : (M : ℝ) * (2 * a) < r := by nlinarith
  obtain ⟨ε, hε, hεbound⟩ := exists_pos_mul_lt (lt_min hχ ha) (Q + B + C + 1)
  have hQε : Q * ε < χ := by
    have := hεbound.trans_le (min_le_left χ a)
    nlinarith [mul_nonneg hB hε.le, mul_nonneg hC hε.le]
  have hBε : B * ε < a := by
    have := hεbound.trans_le (min_le_right χ a)
    nlinarith [mul_nonneg hQ hε.le, mul_nonneg hC hε.le]
  have hCε : C * ε < a := by
    have := hεbound.trans_le (min_le_right χ a)
    nlinarith [mul_nonneg hQ hε.le, mul_nonneg hB hε.le]
  obtain ⟨W, hW, hKW, hWsmall⟩ := hsmall ε hε
  let U : Set E := O ∩ Metric.thickening a K ∩ W
  have hU : IsOpen U := (hO.inter Metric.isOpen_thickening).inter hW
  have hKU : K ⊆ U := by
    intro x hx
    exact ⟨⟨hKO hx, Metric.self_subset_thickening ha K hx⟩, hKW hx⟩
  have hUO : U ⊆ O := fun _ hx => hx.1.1
  have hUv : ∀ R ∈ D, R ∈ U → v R < ε := fun R hRD hRU => hWsmall R hRD hRU.2
  have hpclose : ∀ R ∈ D, R ∈ U → ∃ p ∈ K, dist (π R) p < 2 * a := by
    intro R hRD hRU
    obtain ⟨p, hp, hRp⟩ := Metric.mem_thickening_iff.mp hRU.1.2
    refine ⟨p, hp, ?_⟩
    have htriangle := dist_triangle (π R) R p
    have he := herror R hRD (hUO hRU)
    have hv := hUv R hRD hRU
    have hCv := mul_le_mul_of_nonneg_left hv.le hC
    linarith
  have hpO : ∀ R ∈ D, R ∈ U → π R ∈ O := by
    intro R hRD hRU
    obtain ⟨p, hp, hpp⟩ := hpclose R hRD hRU
    exact hρO (Metric.mem_thickening_iff.mpr ⟨p, hp, hpp.trans h2aρ⟩)
  have hdecay : ∀ R ∈ D, R ∈ U → v (f R) ≤ χ * v R := by
    intro R hRD hRU
    have hn := hnonneg R hRD (hUO hRU)
    have hq := hquadratic R hRD (hUO hRU)
    have hv := hUv R hRD hRU
    have hQv : Q * v R ≤ χ := (mul_le_mul_of_nonneg_left hv.le hQ).trans hQε.le
    nlinarith [mul_le_mul_of_nonneg_right hQv hn]
  refine ⟨U, hU, hKU, B, χ, ⟨hUO, hB, hχ, hχone, hcoef,
    fun R hRD hRU => hprojection R hRD (hUO hRU), hpO, ?_, ?_,
    fun R hRD hRU => hnonneg R hRD (hUO hRU),
    fun R hRD hRU _ => hdecay R hRD hRU,
    fun R hRD hRU => herror R hRD (hUO hRU), ?_, ?_⟩⟩
  · intro R hRD hRU
    obtain ⟨p, hp, hpp⟩ := hpclose R hRD hRU
    exact htube ⟨hprojection R hRD (hUO hRU),
      Metric.mem_thickening_iff.mpr ⟨p, hp, by linarith⟩⟩
  · intro R hRD hRU
    have hpT := hprojection R hRD (hUO hRU)
    obtain ⟨p, hp, hpp⟩ := hpclose R hRD hRU
    have hd := hfLip.dist_le_mul (π R) ⟨Or.inr hpT, hpO R hRD hRU⟩ p
      ⟨Or.inr (hKT hp), hKO hp⟩
    rw [hfix p hp] at hd
    have hmul := mul_le_mul_of_nonneg_left hpp.le hM
    exact htube ⟨hTforward hpT,
      Metric.mem_thickening_iff.mpr ⟨p, hp, lt_of_le_of_lt (hd.trans hmul) h2Mar⟩⟩
  · intro R hRD hRU hfRU
    have hn := hnonneg R hRD (hUO hRU)
    have hpT := hprojection R hRD (hUO hRU)
    have he := herror R hRD (hUO hRU)
    have hef := herror (f R) (hDforward hRD) (hUO hfRU)
    have hd := hfLip.dist_le_mul R ⟨Or.inl hRD, hUO hRU⟩ (π R) ⟨Or.inr hpT, hpO R hRD hRU⟩
    rw [dist_comm R (π R)] at hd
    have hdec := hdecay R hRD hRU
    have htriangle := dist_triangle (π (f R)) (f R) (f (π R))
    have h1 := mul_le_mul_of_nonneg_left hdec hC
    have h2 := mul_le_mul_of_nonneg_left he hM
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχone.le hn) hC
    dsimp [A] at *
    nlinarith
  · intro R hRD hRU Y hYT hY
    obtain ⟨p, hp, hpp⟩ := hpclose R hRD hRU
    have hv := hUv R hRD hRU
    have hBv := (mul_le_mul_of_nonneg_left hv.le hB).trans_lt hBε
    have htriangle := dist_triangle Y (π R) p
    exact htube ⟨hYT, Metric.mem_thickening_iff.mpr ⟨p, hp, by linarith⟩⟩



lemma scalar_shadow_data_of_tube_estimates
    (K T S O : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (π h : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hK : IsCompact K) (hKT : K ⊆ T) (hO : IsOpen O) (hKO : K ⊆ O)
    (hfix : ∀ x ∈ K, pearson x = x)
    (hTforward : Set.MapsTo pearson T T)
    (hScompact : IsCompact S)
    (hSlegal : ∀ Y ∈ S, NaturalDomain Y ∧ Y.rank ≤ 2)
    (hScontinuous : ContinuousOn (@pearson 4) S)
    (hright : ∀ Y ∈ S, pearson (h Y) = Y)
    (hinverse_carrier : Set.MapsTo h S T)
    (L M : NNReal) (hInvLip : LipschitzOnWith L h S)
    (hleft : ∀ Y ∈ T, Y ∈ O → h (pearson Y) = Y)
    (C Q : ℝ) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hfLip : LipschitzOnWith M (@pearson 4) ((K4 ∪ T) ∩ O))
    (hprojection : ∀ R ∈ K4, R ∈ O → π R ∈ T)
    (hnonneg : ∀ R ∈ K4, R ∈ O → 0 ≤ nu R)
    (herror : ∀ R ∈ K4, R ∈ O → dist (π R) R ≤ C * nu R)
    (hquadratic : ∀ R ∈ K4, R ∈ O → nu (pearson R) ≤ Q * (nu R) ^ 2)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ W : Set (Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen W ∧ K ⊆ W ∧ ∀ R ∈ K4, R ∈ W → nu R < ε)
    (r : ℝ) (hr : 0 < r) (htube : T ∩ Metric.thickening r K ⊆ S) :
    ∃ U : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen U ∧ K ⊆ U ∧ Nonempty (ScalarShadowData U) := by
  obtain ⟨U, hU, hKU, B, χ, d⟩ := quantitative_tube_controls pearson π nu K K4 T S O
    hK hKT hO hKO hfix
    (fun R hR => (FixedPoints.GC4.k4_compact_invariant R).2 hR)
    hTforward C Q hC hQ L M hfLip hprojection hnonneg herror hquadratic hsmall r hr htube
  refine ⟨U, hU, hKU, ⟨{
    projection := π
    inverse := h
    middle := S
    carrier := T
    A := C * ((M : ℝ) + 1)
    B := B
    C := C
    χ := χ
    L := L
    compact_middle := hScompact
    middle_legal := hSlegal
    continuous_pearson := hScontinuous
    right_inverse := hright
    inverse_carrier := hinverse_carrier
    inverse_lipschitz := hInvLip
    nonneg_B := d.nonneg_B
    nonneg_χ := d.positive_χ.le
    lt_one_χ := d.lt_one_χ
    coefficient_bound := d.coefficient_bound
    projection_middle := d.projection_middle
    image_middle := d.image_middle
    left_inverse := fun R hR hRU => hleft (π R)
      (d.projection_carrier R hR hRU) (d.projection_outer R hR hRU)
    error_nonneg := d.error_nonneg
    error_decay := d.error_decay
    projection_error := d.projection_error
    step_error := d.step_error
    margin := d.margin
  }⟩⟩


lemma chart_transfer_local_inverse
    {M E : Type*} [MetricSpace M] [MetricSpace E]
    (T : Set M) (f : M → M) (g : E → M) (q : M → E) (a : E)
    (C : Set E) (O : Set M) (hC : IsOpen C) (haC : a ∈ C)
    (hO : IsOpen O) (haO : g a ∈ O)
    (hchart : Set.MapsTo g C T)
    (hqg : ∀ x ∈ C, q (g x) = x)
    (hgq : ∀ x ∈ T, x ∈ O → g (q x) = x)
    (Lg Lq : NNReal) (hgLip : LipschitzOnWith Lg g C) (hqLip : LipschitzOnWith Lq q O)
    (hf : ContinuousOn f O) (hfT : Set.MapsTo f T T) (hfixed : f (g a) = g a)
    (H : E → E) (P Q : Set E) (LH : NNReal)
    (hP : IsOpen P) (haP : a ∈ P) (hQ : IsOpen Q) (haQ : a ∈ Q)
    (hleft : ∀ x ∈ P, H (q (f (g x))) = x)
    (hright : ∀ y ∈ Q, q (f (g (H y))) = y)
    (hHLip : LipschitzOnWith LH H Q) :
    ∃ h : M → M, ∃ U V : Set M, ∃ L : NNReal,
      IsOpen U ∧ g a ∈ U ∧ IsOpen V ∧ g a ∈ V ∧
      U ⊆ O ∧ V ⊆ O ∧ h (g a) = g a ∧
      Set.MapsTo f (T ∩ U) (T ∩ V) ∧
      Set.MapsTo h (T ∩ V) (T ∩ U) ∧
      Set.LeftInvOn h f (T ∩ U) ∧ Set.RightInvOn h f (T ∩ V) ∧
      Set.InjOn f (T ∩ U) ∧ LipschitzOnWith L h V := by
  let h : M → M := fun x => g (H (q x))
  have hqa : q (g a) = a := hqg a haC
  have hHa : H a = a := by
    simpa only [hfixed, hqa] using hleft a haP
  have hha : h (g a) = g a := by simp only [h, hqa, hHa]
  have hqcont : ContinuousAt q (g a) := hqLip.continuousOn.continuousAt (hO.mem_nhds haO)
  have hHcont : ContinuousAt H a := hHLip.continuousOn.continuousAt (hQ.mem_nhds haQ)
  have hgcont : ContinuousAt g a := hgLip.continuousOn.continuousAt (hC.mem_nhds haC)
  have hfcont : ContinuousAt f (g a) := hf.continuousAt (hO.mem_nhds haO)
  have hqLim : Tendsto q (𝓝 (g a)) (𝓝 a) := by simpa only [hqa] using hqcont.tendsto
  have hHqLim : Tendsto (fun x => H (q x)) (𝓝 (g a)) (𝓝 a) := by
    simpa only [hHa, Function.comp_def] using hHcont.tendsto.comp hqLim
  have hhLim : Tendsto h (𝓝 (g a)) (𝓝 (g a)) := hgcont.tendsto.comp hHqLim
  have hfhLim : Tendsto (fun x => f (h x)) (𝓝 (g a)) (𝓝 (g a)) := by
    simpa only [hfixed, Function.comp_def] using hfcont.tendsto.comp hhLim
  let U₀ : Set M := O ∩ q ⁻¹' P
  have hU₀ : IsOpen U₀ := hqLip.continuousOn.isOpen_inter_preimage hO hP
  have haU₀ : g a ∈ U₀ := ⟨haO, by simpa only [Set.mem_preimage, hqa] using haP⟩
  have hleft₀ : Set.LeftInvOn h f (T ∩ U₀) := by
    intro x hx
    have hc := hleft (q x) hx.2.2
    rw [hgq x hx.1 hx.2.1] at hc
    exact (congrArg g hc).trans (hgq x hx.1 hx.2.1)
  let W : Set M := O ∩ q ⁻¹' Q ∩ (fun x => H (q x)) ⁻¹' C ∩
    h ⁻¹' U₀ ∩ (fun x => f (h x)) ⁻¹' O
  have hW : W ∈ 𝓝 (g a) :=
    inter_mem (inter_mem (inter_mem (inter_mem (hO.mem_nhds haO)
      (hqLim.eventually (hQ.mem_nhds haQ)))
      (hHqLim.eventually (hC.mem_nhds haC)))
      (hhLim.eventually (hU₀.mem_nhds haU₀)))
      (hfhLim.eventually (hO.mem_nhds haO))
  obtain ⟨V, hVW, hV, haV⟩ := mem_nhds_iff.mp hW
  have hVO : V ⊆ O := fun x hx => (hVW hx).1.1.1.1
  have hVQ : Set.MapsTo q V Q := fun x hx => (hVW hx).1.1.1.2
  have hVC : Set.MapsTo (fun x => H (q x)) V C := fun x hx => (hVW hx).1.1.2
  have hhVU₀ : Set.MapsTo h V U₀ := fun x hx => (hVW hx).1.2
  have hfhVO : Set.MapsTo (fun x => f (h x)) V O := fun x hx => (hVW hx).2
  have hhVT : Set.MapsTo h V T := fun x hx => hchart (hVC hx)
  have hrightV : Set.RightInvOn h f (T ∩ V) := by
    intro y hy
    have hc := hright (q y) (hVQ hy.2)
    calc
      f (h y) = g (q (f (h y))) := (hgq _ (hfT (hhVT hy.2)) (hfhVO hy.2)).symm
      _ = g (q y) := congrArg g hc
      _ = y := hgq y hy.1 (hVO hy.2)
  let U : Set M := U₀ ∩ f ⁻¹' V
  have hU : IsOpen U := (hf.mono Set.inter_subset_left).isOpen_inter_preimage hU₀ hV
  have haU : g a ∈ U := ⟨haU₀, by simpa only [Set.mem_preimage, hfixed] using haV⟩
  have hUO : U ⊆ O := fun x hx => hx.1.1
  have hleftU : Set.LeftInvOn h f (T ∩ U) := fun x hx => hleft₀ ⟨hx.1, hx.2.1⟩
  have hHqLip : LipschitzOnWith (LH * Lq) (fun x => H (q x)) V :=
    hHLip.comp (hqLip.mono hVO) hVQ
  have hhLip : LipschitzOnWith (Lg * (LH * Lq)) h V := hgLip.comp hHqLip hVC
  refine ⟨h, U, V, Lg * (LH * Lq), hU, haU, hV, haV, hUO, hVO, hha,
    ?_, ?_, hleftU, hrightV, hleftU.injOn, hhLip⟩
  · intro x hx
    exact ⟨hfT hx.1, hx.2.2⟩
  · intro y hy
    exact ⟨hhVT hy.2, hhVU₀ hy.2, by simpa only [Set.mem_preimage, hrightV hy] using hy.2⟩


lemma chart_transfer_of_coordinate_inverse
    {M E : Type*} [MetricSpace M] [MetricSpace E]
    (T : Set M) (f : M → M) (g : E → M) (q : M → E) (a : E)
    (C : Set E) (O : Set M) (hC : IsOpen C) (haC : a ∈ C)
    (hO : IsOpen O) (haO : g a ∈ O)
    (hchart : Set.MapsTo g C T)
    (hqg : ∀ x ∈ C, q (g x) = x)
    (hgq : ∀ x ∈ T, x ∈ O → g (q x) = x)
    (Lg Lq : NNReal) (hgLip : LipschitzOnWith Lg g C) (hqLip : LipschitzOnWith Lq q O)
    (hf : ContinuousOn f O) (hfT : Set.MapsTo f T T) (hfixed : f (g a) = g a)
    (hinverse : ∃ (H : E → E) (P Q : Set E) (LH : NNReal),
      IsOpen P ∧ a ∈ P ∧ IsOpen Q ∧ q (f (g a)) ∈ Q ∧
      (∀ x ∈ P, H (q (f (g x))) = x) ∧
      (∀ y ∈ Q, q (f (g (H y))) = y) ∧ LipschitzOnWith LH H Q) :
    ∃ h : M → M, ∃ U V : Set M, ∃ L : NNReal,
      IsOpen U ∧ g a ∈ U ∧ IsOpen V ∧ g a ∈ V ∧
      U ⊆ O ∧ V ⊆ O ∧ h (g a) = g a ∧
      Set.MapsTo f (T ∩ U) (T ∩ V) ∧
      Set.MapsTo h (T ∩ V) (T ∩ U) ∧
      Set.LeftInvOn h f (T ∩ U) ∧ Set.RightInvOn h f (T ∩ V) ∧
      Set.InjOn f (T ∩ U) ∧ LipschitzOnWith L h V := by
  obtain ⟨H, P, Q, LH, hP, haP, hQ, haQ, hleft, hright, hHLip⟩ := hinverse
  have haQ' : a ∈ Q := by simpa only [hfixed, hqg a haC] using haQ
  exact chart_transfer_local_inverse T f g q a C O hC haC hO haO hchart hqg hgq
    Lg Lq hgLip hqLip hf hfT hfixed H P Q LH hP haP hQ haQ' hleft hright hHLip


lemma unit_pair_arctan (x y : ℝ) (hu : x ^ 2 + y ^ 2 = 1) (hx : 0 < x) :
    Real.cos (Real.arctan (y / x)) = x ∧ Real.sin (Real.arctan (y / x)) = y := by
  have hs : Real.sqrt (1 + (y / x)^2) = x⁻¹ := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.mpr hx)).mpr
    field_simp
    nlinarith
  rw [Real.cos_arctan, Real.sin_arctan, hs]
  constructor
  · simp
  · field_simp

noncomputable def localCircleAngle (β : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  β + Real.arctan ((Real.cos β * v 1 - Real.sin β * v 0) /
    (Real.cos β * v 0 + Real.sin β * v 1))

lemma localCircleAngle_represents (β : ℝ) (v : Fin 2 → ℝ)
    (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (hclose : 0 < Real.cos β * v 0 + Real.sin β * v 1) :
    ![Real.cos (localCircleAngle β v), Real.sin (localCircleAngle β v)] = v := by
  let x := Real.cos β * v 0 + Real.sin β * v 1
  let y := Real.cos β * v 1 - Real.sin β * v 0
  have hβ := Real.cos_sq_add_sin_sq β
  have hu : x^2+y^2=1 := by
    dsimp [x,y]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hβ + hv
  obtain ⟨hc, hs⟩ := unit_pair_arctan x y hu hclose
  ext i
  fin_cases i
  · change Real.cos (β + Real.arctan (y/x)) = v 0
    rw [Real.cos_add, hc, hs]
    dsimp [x,y]
    linear_combination v 0 * hβ
  · change Real.sin (β + Real.arctan (y/x)) = v 1
    rw [Real.sin_add, hc, hs]
    dsimp [x,y]
    linear_combination v 1 * hβ

lemma localCircleAngle_of_angle (β θ : ℝ)
    (hlo : -(Real.pi / 2) < θ - β) (hhi : θ - β < Real.pi / 2) :
    localCircleAngle β ![Real.cos θ, Real.sin θ] = θ := by
  have heq : (Real.cos β * Real.sin θ - Real.sin β * Real.cos θ) /
      (Real.cos β * Real.cos θ + Real.sin β * Real.sin θ) = Real.tan (θ - β) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub]
    congr 1 <;> ring
  change β + Real.arctan ((Real.cos β * Real.sin θ - Real.sin β * Real.cos θ) /
      (Real.cos β * Real.cos θ + Real.sin β * Real.sin θ)) = θ
  rw [heq, Real.arctan_tan hlo hhi]
  ring

noncomputable def rotatePlanarRows (r : ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 2) ℝ := fun i =>
  ![Y i 0 * Real.cos r - Y i 1 * Real.sin r,
    Y i 0 * Real.sin r + Y i 1 * Real.cos r]

lemma rotatePlanarRows_gram (r : ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ) :
    rotatePlanarRows r Y * (rotatePlanarRows r Y)ᵀ = Y * Yᵀ := by
  have h := Real.cos_sq_add_sin_sq r
  ext i j
  change (∑ k : Fin 2, rotatePlanarRows r Y i k * rotatePlanarRows r Y j k) =
    ∑ k : Fin 2, Y i k * Y j k
  simp only [Fin.sum_univ_two]
  dsimp [rotatePlanarRows]
  linear_combination (Y i 0 * Y j 0 + Y i 1 * Y j 1) * h

lemma rotatePlanarRows_unit (r : ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : ∀ i, ∑ j, Y i j ^ 2 = 1) :
    ∀ i, ∑ j, rotatePlanarRows r Y i j ^ 2 = 1 := by
  intro i
  have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i) (rotatePlanarRows_gram r Y)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, hY i] using hh

noncomputable def anchorAngles (θ : Fin 4 → ℝ) (a : Fin 4)
    (R : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ :=
  fun i => localCircleAngle (θ i) (rotatePlanarRows (θ 0) (anchorRows R a) i)

lemma anchorAngles_gram (θ : Fin 4 → ℝ) (a : Fin 4)
    (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R ∈ CFP.CorrelationMatrices 4) (hrank : R.rank ≤ 2) (ha : (R 0 a)^2 < 1)
    (hclose : ∀ i, 0 < Real.cos (θ i) * rotatePlanarRows (θ 0) (anchorRows R a) i 0 +
      Real.sin (θ i) * rotatePlanarRows (θ 0) (anchorRows R a) i 1) :
    angleGram (anchorAngles θ a R) = R := by
  have hG := anchor_rows_gram R hR hrank a ha
  have hunit := rotatePlanarRows_unit (θ 0) (anchorRows R a) hG.2
  have hrows : angleRows (anchorAngles θ a R) = rotatePlanarRows (θ 0) (anchorRows R a) := by
    funext i
    exact localCircleAngle_represents (θ i) _
      (by simpa only [Fin.sum_univ_two] using hunit i) (hclose i)
  unfold angleGram
  rw [hrows, rotatePlanarRows_gram, ← hG.1]

lemma rotate_anchor_angleRows (θ : Fin 4 → ℝ) (a : Fin 4)
    (ha : 0 < Real.sin (θ a - θ 0)) :
    rotatePlanarRows (θ 0) (anchorRows (angleGram θ) a) = angleRows θ := by
  have hs : Real.sqrt (1 - Real.cos (θ 0 - θ a)^2) = Real.sin (θ a - θ 0) := by
    rw [show θ 0 - θ a = -(θ a - θ 0) by ring, Real.cos_neg,
      show 1 - Real.cos (θ a - θ 0)^2 = Real.sin (θ a - θ 0)^2 by
        nlinarith [Real.sin_sq_add_cos_sq (θ a - θ 0)], Real.sqrt_sq_eq_abs, abs_of_pos ha]
  have hy : ∀ i, anchorRows (angleGram θ) a i =
      ![Real.cos (θ i - θ 0), Real.sin (θ i - θ 0)] := by
    intro i
    ext k
    fin_cases k
    · exact angleGram_entry θ i 0
    · change (angleGram θ i a - angleGram θ 0 a * angleGram θ i 0) /
        Real.sqrt (1 - angleGram θ 0 a ^ 2) = Real.sin (θ i - θ 0)
      simp only [angleGram_entry]
      rw [hs, show θ i - θ a = (θ i - θ 0) - (θ a - θ 0) by ring,
        show θ 0 - θ a = -(θ a - θ 0) by ring, Real.cos_sub, Real.cos_neg]
      field_simp [ha.ne']
      ring
  ext i k
  fin_cases k
  · change anchorRows (angleGram θ) a i 0 * Real.cos (θ 0) -
      anchorRows (angleGram θ) a i 1 * Real.sin (θ 0) = Real.cos (θ i)
    rw [hy]
    change Real.cos (θ i - θ 0) * Real.cos (θ 0) -
      Real.sin (θ i - θ 0) * Real.sin (θ 0) = Real.cos (θ i)
    rw [← Real.cos_add]
    congr 1
    ring
  · change anchorRows (angleGram θ) a i 0 * Real.sin (θ 0) +
      anchorRows (angleGram θ) a i 1 * Real.cos (θ 0) = Real.sin (θ i)
    rw [hy]
    change Real.cos (θ i - θ 0) * Real.sin (θ 0) +
      Real.sin (θ i - θ 0) * Real.cos (θ 0) = Real.sin (θ i)
    rw [add_comm, ← Real.sin_add]
    congr 1
    ring

lemma anchorAngles_left_inverse (β θ : Fin 4 → ℝ) (a : Fin 4)
    (h0 : θ 0 = β 0) (ha : 0 < Real.sin (θ a - θ 0))
    (hlo : ∀ i, -(Real.pi / 2) < θ i - β i)
    (hhi : ∀ i, θ i - β i < Real.pi / 2) :
    anchorAngles β a (angleGram θ) = θ := by
  funext i
  unfold anchorAngles
  rw [← h0, rotate_anchor_angleRows θ a ha]
  exact localCircleAngle_of_angle (β i) (θ i) (hlo i) (hhi i)

lemma anchorAngles_first (θ : Fin 4 → ℝ) (a : Fin 4)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hd : R 0 0 = 1) :
    anchorAngles θ a R 0 = θ 0 := by
  change θ 0 + Real.arctan ((Real.cos (θ 0) * _ - Real.sin (θ 0) * _) /
    (Real.cos (θ 0) * _ + Real.sin (θ 0) * _)) = θ 0
  simp only [rotatePlanarRows, anchorRows, hd, mul_one, sub_self, zero_div, zero_mul,
    one_mul, sub_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.cos (θ 0) * Real.sin (θ 0) - Real.sin (θ 0) * Real.cos (θ 0) = 0 by ring]
  simp

local instance instNormedGroupMatB : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → ℝ))
noncomputable local instance instNormedSpaceMatB : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → ℝ))

local instance instNormedGroupMatFourTwo : NormedAddCommGroup (Matrix (Fin 4) (Fin 2) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 2 → ℝ))
noncomputable local instance instNormedSpaceMatFourTwo : NormedSpace ℝ (Matrix (Fin 4) (Fin 2) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 2 → ℝ))

lemma contDiffAt_anchorRows (R : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4)
    (ha : (R 0 a)^2 < 1) : ContDiffAt ℝ 1 (fun M => anchorRows M a) R := by
  have hs : Real.sqrt (1 - (R 0 a)^2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr ha)).ne'
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j
  · change ContDiffAt ℝ 1 (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i 0) R
    fun_prop
  · change ContDiffAt ℝ 1 (fun M : Matrix (Fin 4) (Fin 4) ℝ =>
      (M i a - M 0 a * M i 0) / Real.sqrt (1 - (M 0 a)^2)) R
    apply ContDiffAt.div
    · fun_prop
    · apply ContDiffAt.sqrt
      · fun_prop
      · exact (sub_pos.mpr ha).ne'
    · exact hs

lemma contDiff_rotatePlanarRows (r : ℝ) :
    ContDiff ℝ 1 (rotatePlanarRows r) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> dsimp [rotatePlanarRows] <;> fun_prop

lemma contDiffAt_anchorAngles (θ : Fin 4 → ℝ) (a : Fin 4)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (ha : (R 0 a)^2 < 1)
    (hclose : ∀ i, 0 < Real.cos (θ i) * rotatePlanarRows (θ 0) (anchorRows R a) i 0 +
      Real.sin (θ i) * rotatePlanarRows (θ 0) (anchorRows R a) i 1) :
    ContDiffAt ℝ 1 (anchorAngles θ a) R := by
  have hY : ContDiffAt ℝ 1 (fun M => rotatePlanarRows (θ 0) (anchorRows M a)) R :=
    (contDiff_rotatePlanarRows (θ 0)).contDiffAt.comp R (contDiffAt_anchorRows R a ha)
  have hc (i : Fin 4) (j : Fin 2) : ContDiffAt ℝ 1
      (fun M => rotatePlanarRows (θ 0) (anchorRows M a) i j) R := by
    exact (contDiffAt_pi.mp (contDiffAt_pi.mp hY i)) j
  apply contDiffAt_pi.mpr
  intro i
  unfold anchorAngles localCircleAngle
  apply contDiffAt_const.add
  apply ContDiffAt.arctan
  apply ContDiffAt.div
  · exact (contDiffAt_const.mul (hc i 1)).sub (contDiffAt_const.mul (hc i 0))
  · exact (contDiffAt_const.mul (hc i 0)).add (contDiffAt_const.mul (hc i 1))
  · exact (hclose i).ne'




lemma exists_angle_of_unit_pair (x y : ℝ) (hunit : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  let z : ℂ := ⟨x, y⟩
  have hnorm : ‖z‖ = 1 := by
    have hs : ‖z‖ ^ 2 = 1 := by
      simpa only [Complex.sq_norm, Complex.normSq_apply, z,
        ← pow_two] using hunit
    nlinarith [norm_nonneg z]
  refine ⟨z.arg, ?_, ?_⟩
  · simpa only [hnorm, one_mul] using Complex.norm_mul_cos_arg z
  · simpa only [hnorm, one_mul] using Complex.norm_mul_sin_arg z

lemma exists_angles_of_unit_rows (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : ∀ i, ∑ j : Fin 2, Y i j ^ 2 = 1) :
    ∃ θ : Fin 4 → ℝ, angleRows θ = Y := by
  have hp (i : Fin 4) : ∃ θ : ℝ, Real.cos θ = Y i 0 ∧ Real.sin θ = Y i 1 := by
    apply exists_angle_of_unit_pair
    simpa only [Fin.sum_univ_two] using hY i
  choose θ hc hs using hp
  refine ⟨θ, ?_⟩
  ext i j
  fin_cases j
  · exact hc i
  · exact hs i

lemma angleGram_perm (θ : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    angleGram (θ ∘ π) = (angleGram θ).submatrix π π := by
  ext i j
  simp only [Matrix.submatrix_apply, angleGram_entry, Function.comp_apply]

lemma angleScatter_perm (θ : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    gramScatter (angleRows (θ ∘ π)) = gramScatter (angleRows θ) := by
  rw [angleRows_scatter_formula, angleRows_scatter_formula]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp π (fun i => Real.cos (θ i)^2),
    Equiv.sum_comp π (fun i => Real.sin (θ i)^2),
    Equiv.sum_comp π (fun i => Real.cos (θ i) * Real.sin (θ i)),
    Equiv.sum_comp π (fun i => Real.cos (θ i)), Equiv.sum_comp π (fun i => Real.sin (θ i))]

lemma family_has_mean_real_base_angles (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A ∈ FPC.A) :
    ∃ (θ : Fin 4 → ℝ) (t c : ℝ),
      angleGram θ = A ∧ (∑ i, Real.sin (θ i)) = 0 ∧ (∑ i, Real.cos (θ i)) = 4 * t ∧
      |t| ≤ 1 / 3 ∧ c = 2 * (1 - t ^ 2) ∧ 16 / 9 ≤ c ∧
      gramScatter (angleRows θ) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨u, hu, π, hAeq⟩ := hA
  let v : ℝ → ℝ := fun u => (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3
  let X : ℝ → Matrix (Fin 4) (Fin 2) ℝ := fun u =>
    !![u, Real.sqrt (1 - u ^ 2); u, -Real.sqrt (1 - u ^ 2);
      -v u, Real.sqrt (1 - (v u)^2); -v u, -Real.sqrt (1 - (v u)^2)]
  have hf := (FixedPoints.CFP.unbalanced_four_dimensional_continuum_fixed_points v X
    (fun _ _ => rfl) (fun _ _ => rfl)).2.2 u hu
  obtain ⟨hR, hunit, hscatter, _, _⟩ := hf
  obtain ⟨θ, hθ⟩ := exists_angles_of_unit_rows (X u) hunit
  have hcos (i : Fin 4) : Real.cos (θ i) = X u i 0 := by
    simpa [angleRows] using congrArg (fun Y => Y i 0) hθ
  have hsin (i : Fin 4) : Real.sin (θ i) = X u i 1 := by
    simpa [angleRows] using congrArg (fun Y => Y i 1) hθ
  let t := (u - v u) / 2
  let c := (u + v u)^2
  have hdiff : |u - v u| ≤ 2 / 3 :=
    (FixedPoints.CFP.uniform_centered_row_length_bounds u (v u) (X u) hu rfl rfl).1
  have ht : |t| ≤ 1 / 3 := by
    dsimp [t]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcon := FixedPoints.CFP.sum_difference_conic_identity u (v u) (u + v u) (u - v u)
    hu rfl rfl rfl
  have hc : c = 2 * (1 - t^2) := by dsimp [c, t]; nlinarith [hcon]
  have hcmin : 16 / 9 ≤ c := by
    rw [hc]
    have htl := (abs_le.mp ht).1
    have htu := (abs_le.mp ht).2
    nlinarith [sq_nonneg (t - 1/3), sq_nonneg (t + 1/3)]
  refine ⟨θ ∘ π, t, c, ?_, ?_, ?_, ht, hc, hcmin, ?_⟩
  · rw [angleGram_perm]
    have hg : angleGram θ = CFP.R u := by
      dsimp [angleGram]
      rw [hθ, ← hR]
    rw [hg]
    exact hAeq.symm
  · change (∑ i, Real.sin (θ (π i))) = 0
    rw [Equiv.sum_comp π (fun i => Real.sin (θ i))]
    simp [hsin, X, Fin.sum_univ_four]
  · change (∑ i, Real.cos (θ (π i))) = 4 * t
    rw [Equiv.sum_comp π (fun i => Real.cos (θ i))]
    simp [hcos, X, t, Fin.sum_univ_four]
    ring
  · rw [angleScatter_perm, hθ]
    exact hscatter

lemma scalar_scatter_has_nonparallel_anchor (θ : Fin 4 → ℝ) (c : ℝ)
    (hc : 0 < c) (hscatter : gramScatter (angleRows θ) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ∃ a : Fin 4, Real.sin (θ a - θ 0) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  let v : Fin 2 → ℝ := ![-Real.sin (θ 0), Real.cos (θ 0)]
  have hYv : angleRows θ *ᵥ v = 0 := by
    ext i
    change (∑ j : Fin 2, angleRows θ i j * v j) = 0
    simp only [Fin.sum_univ_two]
    change Real.cos (θ i) * (-Real.sin (θ 0)) + Real.sin (θ i) * Real.cos (θ 0) = 0
    have hh := hnone i
    rw [Real.sin_sub] at hh
    linarith
  have hsv : gramScatter (angleRows θ) *ᵥ v = 0 := by
    simp only [gramScatter, ← Matrix.mulVec_mulVec, hYv, Matrix.mulVec_zero]
  rw [hscatter] at hsv
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec] at hsv
  have hv : v = 0 := (smul_eq_zero.mp hsv).resolve_left (ne_of_gt hc)
  have hv0 := congrFun hv 0
  have hv1 := congrFun hv 1
  dsimp [v] at hv0 hv1
  nlinarith [Real.sin_sq_add_cos_sq (θ 0)]

lemma angleGram_neg (θ : Fin 4 → ℝ) : angleGram (fun i => -θ i) = angleGram θ := by
  ext i j
  rw [angleGram_entry, angleGram_entry]
  rw [show -θ i - -θ j = -(θ i - θ j) by ring, Real.cos_neg]

lemma angleScatter_neg_scalar (θ : Fin 4 → ℝ) (c : ℝ)
    (hscatter : gramScatter (angleRows θ) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    gramScatter (angleRows (fun i => -θ i)) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  have heq : gramScatter (angleRows (fun i => -θ i)) =
      J * gramScatter (angleRows θ) * J := by
    rw [angleRows_scatter_formula, angleRows_scatter_formula]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg] <;> ring
  rw [heq, hscatter]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two]

lemma family_has_positive_anchor_base_angles (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A ∈ FPC.A) :
    ∃ (θ : Fin 4 → ℝ) (t c : ℝ) (a : Fin 4),
      angleGram θ = A ∧ (∑ i, Real.sin (θ i)) = 0 ∧ (∑ i, Real.cos (θ i)) = 4 * t ∧
      |t| ≤ 1 / 3 ∧ c = 2 * (1 - t ^ 2) ∧ 16 / 9 ≤ c ∧
      gramScatter (angleRows θ) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      0 < Real.sin (θ a - θ 0) := by
  obtain ⟨θ, t, c, hGram, hsin, hcos, ht, hc, hcmin, hscatter⟩ :=
    family_has_mean_real_base_angles A hA
  obtain ⟨a, hnonzero⟩ := scalar_scatter_has_nonparallel_anchor θ c (by linarith) hscatter
  by_cases hpos : 0 < Real.sin (θ a - θ 0)
  · exact ⟨θ, t, c, a, hGram, hsin, hcos, ht, hc, hcmin, hscatter, hpos⟩
  · have hneg : Real.sin (θ a - θ 0) < 0 := by
      exact lt_of_le_of_ne (le_of_not_gt hpos) hnonzero
    refine ⟨fun i => -θ i, t, c, a, ?_, ?_, ?_, ht, hc, hcmin,
      angleScatter_neg_scalar θ c hscatter, ?_⟩
    · rw [angleGram_neg]
      exact hGram
    · simpa only [Real.sin_neg, Finset.sum_neg_distrib, neg_zero] using congrArg Neg.neg hsin
    · simpa only [Real.cos_neg] using hcos
    · rw [show -θ a - -θ 0 = -(θ a - θ 0) by ring, Real.sin_neg]
      exact neg_pos.mpr hneg


noncomputable def gaugeGram (r : ℝ) (x : GaugeAngles) : Matrix (Fin 4) (Fin 4) ℝ :=
  angleGram (angleInsert r x).ofLp

lemma angleInsert_gaugeActualAngleMap (r : ℝ) (x : GaugeAngles) (i : Fin 4) :
    angleInsert r (gaugeActualAngleMap r x) i =
      actualAngleMap (angleInsert r x) i - actualAngleMap (angleInsert r x) 0 + r := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [angleInsert]
  · rfl

lemma actualAngleMap_gram_pearson (θ : Angles)
    (hA : 0 < angleScatterA θ)
    (hdet : 0 < angleScatterA θ * angleScatterD θ - angleScatterB θ ^ 2) :
    angleGram (actualAngleMap θ).ofLp = pearson (angleGram θ.ofLp) := by
  exact planarAngleStep_gram_pearson θ.ofLp (angleScatterA θ) (angleScatterB θ)
    (angleScatterD θ) (angleRows_scatter_formula θ.ofLp) hA hdet

lemma gaugeGram_update (r : ℝ) (x : GaugeAngles)
    (hA : 0 < angleScatterA (angleInsert r x))
    (hdet : 0 < angleScatterA (angleInsert r x) * angleScatterD (angleInsert r x) -
      angleScatterB (angleInsert r x) ^ 2) :
    gaugeGram r (gaugeActualAngleMap r x) = pearson (gaugeGram r x) := by
  unfold gaugeGram
  calc
    angleGram (angleInsert r (gaugeActualAngleMap r x)).ofLp =
        angleGram (fun i => actualAngleMap (angleInsert r x) i +
          (r - actualAngleMap (angleInsert r x) 0)) := by
      congr 1
      funext i
      rw [angleInsert_gaugeActualAngleMap]
      ring
    _ = angleGram (actualAngleMap (angleInsert r x)).ofLp := angleGram_add_const _ _
    _ = pearson (angleGram (angleInsert r x).ofLp) :=
      actualAngleMap_gram_pearson _ hA hdet

lemma gaugeGram_entry (r : ℝ) (x : GaugeAngles) (i j : Fin 4) :
    gaugeGram r x i j = Real.cos (angleInsert r x i - angleInsert r x j) :=
  angleGram_entry _ i j

lemma angleInsert_coord_lipschitz (r : ℝ) (i : Fin 4) :
    LipschitzWith 1 (fun x : GaugeAngles => angleInsert r x i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact LipschitzWith.const' r
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (x j) (y j) ≤ (1 : ℝ) * dist x y
    simpa only [one_mul] using PiLp.dist_apply_le x y j

local instance instMetricMatB : MetricSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (MetricSpace (Fin 4 → Fin 4 → ℝ))

lemma gaugeGram_lipschitz (r : ℝ) : LipschitzWith 2 (gaugeGram r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  rw [gaugeGram_entry, gaugeGram_entry]
  have h := Real.lipschitzWith_cos.comp
    ((angleInsert_coord_lipschitz r i).vsub (angleInsert_coord_lipschitz r j))
  convert h.dist_le_mul x y using 1 <;> norm_num

lemma gaugeGram_continuous (r : ℝ) : Continuous (gaugeGram r) :=
  (gaugeGram_lipschitz r).continuous

lemma gaugeGram_locallyLipschitz (r : ℝ) : LocallyLipschitz (gaugeGram r) :=
  (gaugeGram_lipschitz r).locallyLipschitz

lemma gaugeGram_correlation (r : ℝ) (x : GaugeAngles) :
    gaugeGram r x ∈ CFP.CorrelationMatrices 4 :=
  angleGram_correlation _

lemma gaugeGram_rank_le_two (r : ℝ) (x : GaugeAngles) : (gaugeGram r x).rank ≤ 2 :=
  angleGram_rank_le_two _

lemma gaugeGram_natural_of_scatter (r : ℝ) (x : GaugeAngles)
    (hA : 0 < angleScatterA (angleInsert r x))
    (hdet : 0 < angleScatterA (angleInsert r x) * angleScatterD (angleInsert r x) -
      angleScatterB (angleInsert r x) ^ 2) :
    NaturalDomain (gaugeGram r x) :=
  angleGram_natural_of_scatter _ _ _ _ (angleRows_scatter_formula _) hA hdet

lemma gaugeGram_fixed_of_scalar (r : ℝ) (x : GaugeAngles) (c : ℝ)
    (hA : angleScatterA (angleInsert r x) = c)
    (hB : angleScatterB (angleInsert r x) = 0)
    (hD : angleScatterD (angleInsert r x) = c) (hc : 0 < c) :
    pearson (gaugeGram r x) = gaugeGram r x := by
  have ha : 0 < angleScatterA (angleInsert r x) := hA.symm ▸ hc
  have hdet : 0 < angleScatterA (angleInsert r x) * angleScatterD (angleInsert r x) -
      angleScatterB (angleInsert r x) ^ 2 := by
    rw [hA, hB, hD]
    simpa using mul_pos hc hc
  rw [← gaugeGram_update r x ha hdet, gaugeActualAngleMap_fixed_of_scalar r x c hA hB hD]

lemma angleInsert_continuous (r : ℝ) : Continuous (angleInsert r) :=
  continuous_iff_continuousAt.mpr (fun x => (angleInsert_hasStrictFDerivAt r x).continuousAt)

lemma angleScatterA_continuous : Continuous angleScatterA := by
  unfold angleScatterA
  fun_prop

lemma angleScatterB_continuous : Continuous angleScatterB := by
  unfold angleScatterB
  fun_prop

lemma angleScatterD_continuous : Continuous angleScatterD := by
  unfold angleScatterD
  fun_prop

lemma gauge_scatter_positive_eventually (r : ℝ) (x : GaugeAngles) (c : ℝ)
    (hA : angleScatterA (angleInsert r x) = c)
    (hB : angleScatterB (angleInsert r x) = 0)
    (hD : angleScatterD (angleInsert r x) = c) (hc : 0 < c) :
    ∀ᶠ y in 𝓝 x,
      0 < angleScatterA (angleInsert r y) ∧
      0 < angleScatterA (angleInsert r y) * angleScatterD (angleInsert r y) -
        angleScatterB (angleInsert r y) ^ 2 := by
  have hca := angleScatterA_continuous.comp (angleInsert_continuous r)
  have hcb := angleScatterB_continuous.comp (angleInsert_continuous r)
  have hcd := angleScatterD_continuous.comp (angleInsert_continuous r)
  apply Filter.Eventually.and
  · apply (isOpen_lt continuous_const hca).mem_nhds
    change 0 < angleScatterA (angleInsert r x)
    rw [hA]
    exact hc
  · apply (isOpen_lt continuous_const ((hca.mul hcd).sub (hcb.pow 2))).mem_nhds
    change 0 < angleScatterA (angleInsert r x) * angleScatterD (angleInsert r x) -
      angleScatterB (angleInsert r x) ^ 2
    rw [hA, hB, hD]
    simpa using mul_pos hc hc

lemma gauge_coordinate_update_eventuallyEq
    (q : Matrix (Fin 4) (Fin 4) ℝ → GaugeAngles)
    (r : ℝ) (x : GaugeAngles) (t c : ℝ)
    (hμc : ∑ i, Real.cos (angleInsert r x i) = 4 * t)
    (hμs : ∑ i, Real.sin (angleInsert r x i) = 0)
    (hA : angleScatterA (angleInsert r x) = c)
    (hB : angleScatterB (angleInsert r x) = 0)
    (hD : angleScatterD (angleInsert r x) = c) (hc : 0 < c)
    (hq : ∀ᶠ y in 𝓝 x, q (gaugeGram r y) = y) :
    (fun y => q (pearson (gaugeGram r y))) =ᶠ[𝓝 x] gaugeActualAngleMap r := by
  have hG := gaugeActualAngleMap_hasStrictFDerivAt r x t c hμc hμs hA hB hD hc
  have hfix := gaugeActualAngleMap_fixed_of_scalar r x c hA hB hD
  have hlim : Tendsto (gaugeActualAngleMap r) (𝓝 x) (𝓝 x) := by
    simpa only [ContinuousAt, hfix] using hG.continuousAt
  filter_upwards [gauge_scatter_positive_eventually r x c hA hB hD hc,
    hlim.eventually hq] with y hy hqy
  rw [← gaugeGram_update r y hy.1 hy.2]
  exact hqy

lemma gauge_coordinate_update_hasStrictFDerivAt
    (q : Matrix (Fin 4) (Fin 4) ℝ → GaugeAngles)
    (r : ℝ) (x : GaugeAngles) (t c : ℝ)
    (hμc : ∑ i, Real.cos (angleInsert r x i) = 4 * t)
    (hμs : ∑ i, Real.sin (angleInsert r x i) = 0)
    (hA : angleScatterA (angleInsert r x) = c)
    (hB : angleScatterB (angleInsert r x) = 0)
    (hD : angleScatterD (angleInsert r x) = c) (hc : 0 < c)
    (hq : ∀ᶠ y in 𝓝 x, q (gaugeGram r y) = y) :
    HasStrictFDerivAt (fun y => q (pearson (gaugeGram r y)))
      (angleGauge.comp ((angleDerivative (angleInsert r x) t c).comp angleInsertZero)) x :=
  (gaugeActualAngleMap_hasStrictFDerivAt r x t c hμc hμs hA hB hD hc).congr_of_eventuallyEq
    (gauge_coordinate_update_eventuallyEq q r x t c hμc hμs hA hB hD hc hq).symm

lemma gauge_coordinate_update_local_lipschitz_inverse
    (q : Matrix (Fin 4) (Fin 4) ℝ → GaugeAngles)
    (r : ℝ) (x : GaugeAngles) (t c : ℝ)
    (hμc : ∑ i, Real.cos (angleInsert r x i) = 4 * t)
    (hμs : ∑ i, Real.sin (angleInsert r x i) = 0)
    (hA : angleScatterA (angleInsert r x) = c)
    (hB : angleScatterB (angleInsert r x) = 0)
    (hD : angleScatterD (angleInsert r x) = c) (ht : |t| ≤ 1 / 3) (hc : 16 / 9 ≤ c)
    (hq : ∀ᶠ y in 𝓝 x, q (gaugeGram r y) = y) :
    ∃ (h : GaugeAngles → GaugeAngles) (U V : Set GaugeAngles) (L : ℝ≥0),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ x ∈ V ∧
      (∀ y ∈ U, h (q (pearson (gaugeGram r y))) = y) ∧
      (∀ z ∈ V, q (pearson (gaugeGram r (h z))) = z) ∧ LipschitzOnWith L h V := by
  have hcpos : 0 < c := by linarith
  have hf := gauge_coordinate_update_hasStrictFDerivAt q r x t c hμc hμs hA hB hD hcpos hq
  have hi := gauge_composed_derivative_injective _
    (angleDerivative_injective (angleInsert r x) t c ht hc)
    (angleDerivative_angleOnes (angleInsert r x) t c hμc hμs hA hB hD)
  have hfix : q (pearson (gaugeGram r x)) = x := by
    rw [gaugeGram_fixed_of_scalar r x c hA hB hD hcpos]
    exact hq.self_of_nhds
  obtain ⟨h, U, V, L, hU, hxU, hV, hxV, hleft, hright, hLip⟩ :=
    local_lipschitz_inverse_of_injective_strict_derivative _ x _ hf hi
  exact ⟨h, U, V, L, hU, hxU, hV, hfix ▸ hxV, hleft, hright, hLip⟩




lemma relative_injective_neighborhood_of_compact
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : X → X) (K T : Set X) (hK : IsCompact K) (hKT : K ⊆ T)
    (hf : ContinuousOn f T) (hfix : ∀ x ∈ K, f x = x)
    (hlocal : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Set.InjOn f (T ∩ U)) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ Set.InjOn f (T ∩ U) := by
  let K' : Set T := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    hK (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hKT)
  have hf' : Continuous (fun x : T => f x.val) := hf.domRestrict
  have hi : Set.InjOn (fun x : T => f x.val) K' := by
    intro x hx y hy hxy
    apply Subtype.ext
    simpa only [hfix x.val hx, hfix y.val hy] using hxy
  have hl : ∀ x ∈ K', ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ Set.InjOn (fun y : T => f y.val) U := by
    intro x hx
    obtain ⟨U, hU, hxU, hinj⟩ := hlocal x.val hx
    refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU, ?_⟩
    intro y hy z hz heq
    exact Subtype.ext (hinj ⟨y.property, hy⟩ ⟨z.property, hz⟩ heq)
  obtain ⟨U', hU', hKU', hinj⟩ := injective_neighborhood_of_compact _ K' hK' hf' hi hl
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp hU'
  refine ⟨U, hU, ?_, ?_⟩
  · intro x hx
    have := hKU' (show (⟨x, hKT hx⟩ : T) ∈ K' from hx)
    rwa [← heq] at this
  · intro x hx y hy hxy
    have hx' : (⟨x, hx.1⟩ : T) ∈ U' := by rw [← heq]; exact hx.2
    have hy' : (⟨y, hy.1⟩ : T) ∈ U' := by rw [← heq]; exact hy.2
    exact congrArg Subtype.val (hinj hx' hy' hxy)

lemma relative_compact_inverse
    {X : Type*} [MetricSpace X] [Nonempty X]
    (f : X → X) (K T : Set X) (hK : IsCompact K) (hKT : K ⊆ T)
    (hf : ContinuousOn f T) (hfix : ∀ x ∈ K, f x = x)
    (hlocal : ∀ x ∈ K, ∃ (h : X → X) (U V : Set X) (L : NNReal),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ x ∈ V ∧ h x = x ∧
      Set.MapsTo h (T ∩ V) T ∧ Set.RightInvOn h f (T ∩ V) ∧
      Set.InjOn f (T ∩ U) ∧ LipschitzOnWith L h V) :
    ∃ (h : X → X) (U V : Set X), IsOpen U ∧ K ⊆ U ∧ IsOpen V ∧ K ⊆ V ∧
      Set.LeftInvOn h f (T ∩ U) ∧ Set.RightInvOn h f (T ∩ V) ∧
      Set.MapsTo h (T ∩ V) T ∧ LocallyLipschitzOn (T ∩ V) h := by
  classical
  have hlocalinj : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Set.InjOn f (T ∩ U) := by
    intro x hx
    obtain ⟨h, U, V, L, hU, hxU, _, _, _, _, _, hinj, _⟩ := hlocal x hx
    exact ⟨U, hU, hxU, hinj⟩
  obtain ⟨U, hU, hKU, hinj⟩ := relative_injective_neighborhood_of_compact f K T hK hKT hf hfix hlocalinj
  let h : X → X := Function.invFunOn f (T ∩ U)
  have hleft : Set.LeftInvOn h f (T ∩ U) := hinj.leftInvOn_invFunOn
  have hcharts : ∀ x : K, ∃ (W : Set X) (g : X → X) (C : NNReal),
      IsOpen W ∧ x.val ∈ W ∧ Set.MapsTo g (T ∩ W) (T ∩ U) ∧
      Set.RightInvOn g f (T ∩ W) ∧ LipschitzOnWith C g W := by
    intro x
    obtain ⟨g, P, Q, C, _, _, hQ, hxQ, hgx, hmaps, hright, _, hLip⟩ := hlocal x.val x.property
    refine ⟨Q ∩ g ⁻¹' U, g, C, hLip.continuousOn.isOpen_inter_preimage hQ hU,
      ⟨hxQ, by change g x.val ∈ U; rw [hgx]; exact hKU x.property⟩, ?_, ?_, hLip.mono Set.inter_subset_left⟩
    · intro y hy
      exact ⟨hmaps ⟨hy.1, hy.2.1⟩, hy.2.2⟩
    · intro y hy
      exact hright ⟨hy.1, hy.2.1⟩
  choose W g C hWo hxW hmaps hright hLip using hcharts
  have hagree : ∀ p : K, ∀ y ∈ T ∩ W p, h y = g p y := by
    intro p y hy
    calc
      h y = h (f (g p y)) := congrArg h (hright p hy).symm
      _ = g p y := hleft (hmaps p hy)
  let V : Set X := ⋃ p : K, W p
  have hV : IsOpen V := isOpen_iUnion hWo
  have hKV : K ⊆ V := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  refine ⟨h, U, V, hU, hKU, hV, hKV, hleft, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hy.2
    rw [hagree p y ⟨hy.1, hp⟩]
    exact hright p ⟨hy.1, hp⟩
  · intro y hy
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hy.2
    rw [hagree p y ⟨hy.1, hp⟩]
    exact (hmaps p ⟨hy.1, hp⟩).1
  · intro y hy
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hy.2
    refine ⟨C p, (T ∩ V) ∩ W p, inter_mem_nhdsWithin _ ((hWo p).mem_nhds hp), ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    rw [hagree p x ⟨hx.1.1, hx.2⟩, hagree p z ⟨hz.1.1, hz.2⟩]
    exact (hLip p).dist_le_mul x hx.2 z hz.2

lemma lipschitz_neighborhood_of_compact
    {X Y : Type*} [MetricSpace X] [LocallyCompactSpace X] [MetricSpace Y]
    (f : X → Y) (K : Set X) (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ C : NNReal, LipschitzOnWith C f W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ∃ C : NNReal, LipschitzOnWith C f U := by
  classical
  choose W hWo hxW C hLip using fun x : K => hlocal x.val x.property
  let V : Set X := ⋃ p : K, W p
  have hV : IsOpen V := isOpen_iUnion hWo
  have hKV : K ⊆ V := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  obtain ⟨S, hS, _, hSV, _, r, hr, htube⟩ := compact_middle_of_closed_carrier K Set.univ Set.univ V
    hK isClosed_univ (Set.subset_univ _) (Set.subset_univ _) hV hKV (Set.subset_univ _)
  have hlocalS : LocallyLipschitzOn S f := by
    intro x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hSV hx)
    exact ⟨C p, S ∩ W p, inter_mem_nhdsWithin _ ((hWo p).mem_nhds hp),
      (hLip p).mono Set.inter_subset_right⟩
  obtain ⟨L, hL⟩ := hlocalS.exists_lipschitzOnWith_of_compact hS
  refine ⟨Metric.thickening r K, Metric.isOpen_thickening, Metric.self_subset_thickening hr K,
    L, hL.mono ?_⟩
  intro x hx
  exact htube ⟨Set.mem_univ _, hx⟩

local instance instLocallyCompactMat : LocallyCompactSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))

def scalarRankTwoCarrier : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {Y | NaturalDomain Y ∧ Y.rank ≤ 2}

lemma scalar_rank_two_carrier_forward :
    Set.MapsTo (@pearson 4) scalarRankTwoCarrier scalarRankTwoCarrier := by
  intro R hR
  have hF := (FixedPoints.CFP.natural_domain_rank_forward_invariance 4 (by norm_num)).2.2.1 R hR.1
  refine ⟨hF.2.2, ?_⟩
  rw [hF.1]
  exact hF.2.1.trans ((min_le_left _ _).trans hR.2)

lemma scalar_rank_two_carrier_continuous :
    ContinuousOn (@pearson 4) scalarRankTwoCarrier := by
  intro R hR
  obtain ⟨W, hW, hRW, C, hLip⟩ := locally_lipschitz_pearson R hR.1
  exact (hLip.continuousOn.continuousAt (hW.mem_nhds hRW)).continuousWithinAt

lemma scalar_rank_two_closed_carrier :
    IsClosed {Y : Matrix (Fin 4) (Fin 4) ℝ |
      Y ∈ CFP.CorrelationMatrices 4 ∧ Y.rank ≤ 2} := by
  have hrank := FixedPoints.Proofs.GC4.rank_cluster_set.rank_lowerSemicontinuous.isClosed_preimage 2
  have hcorr : IsClosed (CFP.CorrelationMatrices 4) := by
    change IsClosed ({R : Matrix (Fin 4) (Fin 4) ℝ | R.PosSemidef} ∩
      {R : Matrix (Fin 4) (Fin 4) ℝ | ∀ i, R i i = 1})
    apply Matrix.posSemidef_is_closed.inter
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_eq (continuous_id.matrix_elem i i) continuous_const)
  exact hcorr.inter hrank

lemma scalar_family_subset_rank_two_carrier : FPC.A ⊆ scalarRankTwoCarrier := by
  intro A hA
  exact ⟨(fixed_family_fixed A hA).1,
    ((FixedPoints.FPC.rank_cardinality_continuous_family (by norm_num)).2 A hA).1.le⟩

lemma scalar_shadow_data_from_relative_local_inverses
    (hlocal : ∀ A ∈ FPC.A,
      ∃ (h : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
        (U V : Set (Matrix (Fin 4) (Fin 4) ℝ)) (L : NNReal),
        IsOpen U ∧ A ∈ U ∧ IsOpen V ∧ A ∈ V ∧ h A = A ∧
        Set.MapsTo h (scalarRankTwoCarrier ∩ V) scalarRankTwoCarrier ∧
        Set.RightInvOn h pearson (scalarRankTwoCarrier ∩ V) ∧
        Set.InjOn pearson (scalarRankTwoCarrier ∩ U) ∧ LipschitzOnWith L h V) :
    ∃ U : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen U ∧ FPC.A ⊆ U ∧ Nonempty (ScalarShadowData U) := by
  obtain ⟨h, Us, Vs, hUs, hAUs, hVs, hAVs, hleft, hright, hmaps, hlocLip⟩ :=
    relative_compact_inverse pearson FPC.A scalarRankTwoCarrier compact_fixed_family
      scalar_family_subset_rank_two_carrier scalar_rank_two_carrier_continuous
      (fun A hA => (fixed_family_fixed A hA).2) hlocal
  obtain ⟨Wp, hWp, hAWp, M, hPearsonLip⟩ := lipschitz_neighborhood_of_compact pearson FPC.A
    compact_fixed_family (fun A hA => locally_lipschitz_pearson A (fixed_family_fixed A hA).1)
  obtain ⟨Q, Wq, hQ, hWq, hAWq, hquadratic⟩ := FixedPoints.GC4.quadratic_transverse_estimate
    FPC.A (by simp [rankTwoFixedSets])
  obtain ⟨Wn, hWn, hAWn, hsmalln⟩ := scalar_neighborhood_small_nu (1 / 16) (by norm_num)
  obtain ⟨π, hπ⟩ := exists_rank_two_approximation_map
  let O : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    Us ∩ Vs ∩ Wp ∩ Wq ∩ Wn ∩ {Y | Y ≠ onesMat 4}
  have hO : IsOpen O := ((((hUs.inter hVs).inter hWp).inter hWq).inter hWn).inter isOpen_ne
  have hAO : FPC.A ⊆ O := by
    intro A hA
    exact ⟨⟨⟨⟨⟨hAUs hA, hAVs hA⟩, hAWp hA⟩, hAWq hA⟩, hAWn hA⟩,
      (fixed_family_fixed A hA).1.2.2⟩
  have hOUs : O ⊆ Us := fun _ hY => hY.1.1.1.1.1
  have hOVs : O ⊆ Vs := fun _ hY => hY.1.1.1.1.2
  have hOWp : O ⊆ Wp := fun _ hY => hY.1.1.1.2
  have hOWq : O ⊆ Wq := fun _ hY => hY.1.1.2
  have hOWn : O ⊆ Wn := fun _ hY => hY.1.2
  let F : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    {Y | Y ∈ CFP.CorrelationMatrices 4 ∧ Y.rank ≤ 2}
  have hTF : scalarRankTwoCarrier ⊆ F := by
    intro Y hY
    exact ⟨⟨hY.1.1, hY.1.2.1⟩, hY.2⟩
  have hFO : F ∩ O ⊆ scalarRankTwoCarrier := by
    intro Y hY
    exact ⟨⟨hY.1.1.1, hY.1.1.2, hY.2.2⟩, hY.1.2⟩
  obtain ⟨S, hScompact, hST, hSO, _, r, hr, htube⟩ :=
    compact_middle_of_closed_carrier FPC.A F scalarRankTwoCarrier O compact_fixed_family
      scalar_rank_two_closed_carrier (scalar_family_subset_rank_two_carrier.trans hTF) hTF hO hAO hFO
  have hSsub : S ⊆ scalarRankTwoCarrier ∩ Vs := fun Y hY => ⟨hST hY, hOVs (hSO hY)⟩
  obtain ⟨L, hInverseLip⟩ := (hlocLip.mono hSsub).exists_lipschitzOnWith_of_compact hScompact
  refine scalar_shadow_data_of_tube_estimates FPC.A scalarRankTwoCarrier S O π h
    compact_fixed_family scalar_family_subset_rank_two_carrier hO hAO
    (fun A hA => (fixed_family_fixed A hA).2) scalar_rank_two_carrier_forward
    hScompact (fun Y hY => hST hY)
    (hPearsonLip.continuousOn.mono (hSO.trans hOWp))
    (fun Y hY => hright (hSsub hY)) (fun Y hY => hmaps (hSsub hY))
    L M hInverseLip (fun Y hYT hYO => hleft ⟨hYT, hOUs hYO⟩)
    4 Q (by norm_num) hQ.le
    (hPearsonLip.mono (fun Y hY => hOWp hY.2)) ?_ ?_ ?_ ?_ ?_ r hr htube
  · intro R hR hRO
    exact ⟨(hπ R hR (hsmalln R (hOWn hRO) hR.1.1)).1,
      (hπ R hR (hsmalln R (hOWn hRO) hR.1.1)).2.1⟩
  · intro R hR _
    exact nu_nonneg_of_psd R hR.1.1
  · intro R hR hRO
    simpa only [dist_comm] using (hπ R hR (hsmalln R (hOWn hRO) hR.1.1)).2.2
  · intro R hR hRO
    exact hquadratic R
      (FixedPoints.Proofs.GC4.cluster_set_forward_invariant.k4_legal hR) (hOWq hRO)
  · intro ε hε
    obtain ⟨W, hW, hAW, hs⟩ := scalar_neighborhood_small_nu ε hε
    exact ⟨W, hW, hAW, fun R hR hRW => hs R hRW hR.1.1⟩

lemma scalar_retention_from_relative_local_inverses
    (hlocal : ∀ A ∈ FPC.A,
      ∃ (h : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
        (U V : Set (Matrix (Fin 4) (Fin 4) ℝ)) (L : NNReal),
        IsOpen U ∧ A ∈ U ∧ IsOpen V ∧ A ∈ V ∧ h A = A ∧
        Set.MapsTo h (scalarRankTwoCarrier ∩ V) scalarRankTwoCarrier ∧
        Set.RightInvOn h pearson (scalarRankTwoCarrier ∩ V) ∧
        Set.InjOn pearson (scalarRankTwoCarrier ∩ U) ∧ LipschitzOnWith L h V) :
    ∃ W : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen W ∧ FPC.A ⊆ W ∧
      ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ, IsLegalOrbit R →
        (∀ j, R j ∈ W) → ∃ X, Tendsto R atTop (𝓝 X) := by
  obtain ⟨U, hU, hAU, ⟨d⟩⟩ := scalar_shadow_data_from_relative_local_inverses hlocal
  refine ⟨U, hU, hAU, ?_⟩
  intro R hR hRU
  obtain ⟨X, _, hlim⟩ := retained_convergence_of_shadow_data U d R hR hRU
  exact ⟨X, hlim⟩




noncomputable def angleTail (θ : Fin 4 → ℝ) : GaugeAngles :=
  WithLp.toLp 2 (fun i : Fin 3 => θ i.succ)

noncomputable def anchorGauge (θ : Fin 4 → ℝ) (a : Fin 4)
    (R : Matrix (Fin 4) (Fin 4) ℝ) : GaugeAngles := angleTail (anchorAngles θ a R)

lemma angleInsert_tail_apply (θ : Fin 4 → ℝ) (i : Fin 4) :
    angleInsert (θ 0) (angleTail θ) i = θ i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

lemma gaugeGram_tail (θ : Fin 4 → ℝ) : gaugeGram (θ 0) (angleTail θ) = angleGram θ := by
  unfold gaugeGram
  congr 1
  funext i
  exact angleInsert_tail_apply θ i

lemma anchorGauge_gaugeGram_eventually (θ : Fin 4 → ℝ) (a : Fin 4)
    (ha : 0 < Real.sin (θ a - θ 0)) :
    ∀ᶠ y in 𝓝 (angleTail θ), anchorGauge θ a (gaugeGram (θ 0) y) = y := by
  have hpos : ∀ᶠ y in 𝓝 (angleTail θ),
      0 < Real.sin (angleInsert (θ 0) y a - angleInsert (θ 0) y 0) := by
    apply (isOpen_lt continuous_const (Real.continuous_sin.comp
      ((angleInsert_coord_lipschitz (θ 0) a).continuous.sub
        (angleInsert_coord_lipschitz (θ 0) 0).continuous))).mem_nhds
    change 0 < Real.sin (angleInsert (θ 0) (angleTail θ) a - angleInsert (θ 0) (angleTail θ) 0)
    simpa only [angleInsert_tail_apply] using ha
  have hnear : ∀ᶠ y in 𝓝 (angleTail θ), ∀ i : Fin 4,
      -(Real.pi / 2) < angleInsert (θ 0) y i - θ i ∧
      angleInsert (θ 0) y i - θ i < Real.pi / 2 := by
    apply Filter.eventually_all.mpr
    intro i
    have hi : Tendsto (fun y : GaugeAngles => angleInsert (θ 0) y i)
        (𝓝 (angleTail θ)) (𝓝 (θ i)) := by
      have hi0 : ContinuousAt (fun y : GaugeAngles => angleInsert (θ 0) y i) (angleTail θ) :=
        (angleInsert_coord_lipschitz (θ 0) i).continuous.continuousAt
      simpa only [ContinuousAt, angleInsert_tail_apply] using hi0
    have hn := hi.eventually (isOpen_Ioo.mem_nhds
      (show θ i ∈ Set.Ioo (θ i - Real.pi / 2) (θ i + Real.pi / 2) by
        constructor <;> linarith [Real.pi_pos]))
    filter_upwards [hn] with y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  filter_upwards [hpos, hnear] with y hypos hynear
  have heq := anchorAngles_left_inverse θ (angleInsert (θ 0) y).ofLp a rfl hypos
    (fun i => (hynear i).1) (fun i => (hynear i).2)
  apply PiLp.ext
  intro i
  exact congrFun heq i.succ

lemma positive_anchor_base_conditions (θ : Fin 4 → ℝ) (a : Fin 4)
    (ha : 0 < Real.sin (θ a - θ 0)) :
    (angleGram θ 0 a)^2 < 1 ∧
    ∀ i, 0 < Real.cos (θ i) * rotatePlanarRows (θ 0) (anchorRows (angleGram θ) a) i 0 +
      Real.sin (θ i) * rotatePlanarRows (θ 0) (anchorRows (angleGram θ) a) i 1 := by
  constructor
  · rw [angleGram_entry, show θ 0 - θ a = -(θ a - θ 0) by ring, Real.cos_neg]
    nlinarith [Real.sin_sq_add_cos_sq (θ a - θ 0), sq_pos_of_pos ha]
  · intro i
    rw [rotate_anchor_angleRows θ a ha]
    change 0 < Real.cos (θ i) * Real.cos (θ i) + Real.sin (θ i) * Real.sin (θ i)
    nlinarith [Real.cos_sq_add_sin_sq (θ i)]

lemma anchorGauge_contDiffAt_base (θ : Fin 4 → ℝ) (a : Fin 4)
    (ha : 0 < Real.sin (θ a - θ 0)) :
    ContDiffAt ℝ 1 (anchorGauge θ a) (angleGram θ) := by
  have hc := positive_anchor_base_conditions θ a ha
  have hd := contDiffAt_anchorAngles θ a (angleGram θ) hc.1 hc.2
  apply (contDiffAt_piLp 2).mpr
  intro i
  exact (contDiffAt_pi.mp hd) i.succ

lemma anchorGauge_right_inverse (θ : Fin 4 → ℝ) (a : Fin 4)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R) (hrank : R.rank ≤ 2)
    (ha : (R 0 a)^2 < 1)
    (hclose : ∀ i, 0 < Real.cos (θ i) * rotatePlanarRows (θ 0) (anchorRows R a) i 0 +
      Real.sin (θ i) * rotatePlanarRows (θ 0) (anchorRows R a) i 1) :
    gaugeGram (θ 0) (anchorGauge θ a R) = R := by
  have hi : (angleInsert (θ 0) (anchorGauge θ a R)).ofLp = anchorAngles θ a R := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (anchorAngles_first θ a R (hR.2.1 0)).symm
    · rfl
  unfold gaugeGram
  rw [hi]
  exact anchorAngles_gram θ a R ⟨hR.1, hR.2.1⟩ hrank ha hclose

lemma anchor_conditions_eventually (θ : Fin 4 → ℝ) (a : Fin 4)
    (ha : 0 < Real.sin (θ a - θ 0)) :
    ∀ᶠ R in 𝓝 (angleGram θ), (R 0 a)^2 < 1 ∧
      ∀ i, 0 < Real.cos (θ i) * rotatePlanarRows (θ 0) (anchorRows R a) i 0 +
        Real.sin (θ i) * rotatePlanarRows (θ 0) (anchorRows R a) i 1 := by
  have hb := positive_anchor_base_conditions θ a ha
  have hsq : ∀ᶠ R in 𝓝 (angleGram θ), (R 0 a)^2 < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hb.1
  have hY := (contDiff_rotatePlanarRows (θ 0)).contDiffAt.comp (angleGram θ)
    (contDiffAt_anchorRows (angleGram θ) a hb.1)
  have hclose : ∀ᶠ R in 𝓝 (angleGram θ), ∀ i,
      0 < Real.cos (θ i) * rotatePlanarRows (θ 0) (anchorRows R a) i 0 +
        Real.sin (θ i) * rotatePlanarRows (θ 0) (anchorRows R a) i 1 := by
    apply Filter.eventually_all.mpr
    intro i
    have h0 := ((contDiffAt_pi.mp (contDiffAt_pi.mp hY i)) 0).continuousAt
    have h1 := ((contDiffAt_pi.mp (contDiffAt_pi.mp hY i)) 1).continuousAt
    exact ((continuousAt_const.mul h0).add (continuousAt_const.mul h1)).eventually
      (isOpen_Ioi.mem_nhds (hb.2 i))
  exact hsq.and hclose

abbrev scalarRankTwoDomain : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {R | NaturalDomain R ∧ R.rank ≤ 2}

lemma scalar_angle_chart_package (θ : Fin 4 → ℝ) (a : Fin 4) (c : ℝ)
    (ha : 0 < Real.sin (θ a - θ 0)) (hNat : NaturalDomain (angleGram θ))
    (hA : angleScatterA (angleInsert (θ 0) (angleTail θ)) = c)
    (hB : angleScatterB (angleInsert (θ 0) (angleTail θ)) = 0)
    (hD : angleScatterD (angleInsert (θ 0) (angleTail θ)) = c) (hc : 0 < c) :
    ∃ (C : Set GaugeAngles) (O : Set (Matrix (Fin 4) (Fin 4) ℝ)) (Lq : NNReal),
      IsOpen C ∧ angleTail θ ∈ C ∧ IsOpen O ∧ angleGram θ ∈ O ∧
      Set.MapsTo (gaugeGram (θ 0)) C scalarRankTwoDomain ∧
      (∀ x ∈ C, anchorGauge θ a (gaugeGram (θ 0) x) = x) ∧
      (∀ R ∈ scalarRankTwoDomain, R ∈ O → gaugeGram (θ 0) (anchorGauge θ a R) = R) ∧
      LipschitzOnWith Lq (anchorGauge θ a) O ∧ ContinuousOn (@pearson 4) O := by
  have hqg := anchorGauge_gaugeGram_eventually θ a ha
  have hpos := gauge_scatter_positive_eventually (θ 0) (angleTail θ) c hA hB hD hc
  obtain ⟨C, hCsub, hC, hxC⟩ := mem_nhds_iff.mp (hqg.and hpos)
  obtain ⟨Lq, Q, hQ, hqLip⟩ := (anchorGauge_contDiffAt_base θ a ha).exists_lipschitzOnWith
  obtain ⟨W, hW, hxW, Lf, hfLip⟩ := locally_lipschitz_pearson (angleGram θ) hNat
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hQ (hW.mem_nhds hxW)) (anchor_conditions_eventually θ a ha))
  refine ⟨C, O, Lq, hC, hxC, hO, hxO, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨gaugeGram_natural_of_scatter (θ 0) y (hCsub hy).2.1 (hCsub hy).2.2,
      gaugeGram_rank_le_two (θ 0) y⟩
  · intro y hy
    exact (hCsub hy).1
  · intro R hR hRO
    exact anchorGauge_right_inverse θ a R hR.1 hR.2 (hOsub hRO).2.1 (hOsub hRO).2.2
  · exact hqLip.mono (fun R hRO => (hOsub hRO).1.1)
  · exact hfLip.continuousOn.mono (fun R hRO => (hOsub hRO).1.2)

lemma scalarRankTwoDomain_forward : Set.MapsTo (@pearson 4) scalarRankTwoDomain scalarRankTwoDomain := by
  intro R hR
  have hf := (FixedPoints.CFP.natural_domain_rank_forward_invariance 4 (by norm_num)).2.2.1 R hR.1
  refine ⟨hf.2.2, ?_⟩
  rw [hf.1]
  exact (hf.2.1.trans (min_le_left _ _)).trans hR.2

lemma scalar_family_pointwise_local_inverse (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A ∈ FPC.A) :
    ∃ (h : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
      (U V : Set (Matrix (Fin 4) (Fin 4) ℝ)) (L : NNReal),
      IsOpen U ∧ A ∈ U ∧ IsOpen V ∧ A ∈ V ∧ h A = A ∧
      Set.MapsTo h (scalarRankTwoDomain ∩ V) scalarRankTwoDomain ∧
      Set.RightInvOn h pearson (scalarRankTwoDomain ∩ V) ∧
      Set.InjOn pearson (scalarRankTwoDomain ∩ U) ∧ LipschitzOnWith L h V := by
  obtain ⟨θ, t, c, a, hGram, hsin, hcos, ht, _, hc, hscatter, ha⟩ :=
    family_has_positive_anchor_base_angles A hA
  have hcpos : 0 < c := by linarith
  have hAc : angleScatterA (angleInsert (θ 0) (angleTail θ)) = c := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hscatter
    simpa [angleRows_scatter_formula, angleScatterA, angleInsert_tail_apply] using he
  have hBc : angleScatterB (angleInsert (θ 0) (angleTail θ)) = 0 := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hscatter
    simpa [angleRows_scatter_formula, angleScatterB, angleInsert_tail_apply] using he
  have hDc : angleScatterD (angleInsert (θ 0) (angleTail θ)) = c := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hscatter
    simpa [angleRows_scatter_formula, angleScatterD, angleInsert_tail_apply] using he
  have hNat : NaturalDomain (angleGram θ) := by
    rw [hGram]
    exact (fixed_family_fixed A hA).1
  obtain ⟨C, O, Lq, hC, hxC, hO, hxO, hchart, hqg, hgq, hqLip, hf⟩ :=
    scalar_angle_chart_package θ a c ha hNat hAc hBc hDc hcpos
  have hqevent := anchorGauge_gaugeGram_eventually θ a ha
  have hcos' : ∑ i, Real.cos (angleInsert (θ 0) (angleTail θ) i) = 4 * t := by
    simpa only [angleInsert_tail_apply] using hcos
  have hsin' : ∑ i, Real.sin (angleInsert (θ 0) (angleTail θ) i) = 0 := by
    simpa only [angleInsert_tail_apply] using hsin
  have hinverse := gauge_coordinate_update_local_lipschitz_inverse (anchorGauge θ a)
    (θ 0) (angleTail θ) t c hcos' hsin' hAc hBc hDc ht hc hqevent
  have hfixed := gaugeGram_fixed_of_scalar (θ 0) (angleTail θ) c hAc hBc hDc hcpos
  have hqfixed : anchorGauge θ a (pearson (gaugeGram (θ 0) (angleTail θ))) = angleTail θ := by
    rw [hfixed]
    exact hqevent.self_of_nhds
  have hxO' : gaugeGram (θ 0) (angleTail θ) ∈ O := by rwa [gaugeGram_tail]
  obtain ⟨h, U, V, L, hU, hxU, hV, hxV, _, _, hhfix, _, hmap, _, hright, hinj, hLip⟩ :=
    chart_transfer_of_coordinate_inverse scalarRankTwoDomain pearson (gaugeGram (θ 0))
      (anchorGauge θ a) (angleTail θ) C O hC hxC hO hxO' hchart hqg hgq 2 Lq
      (gaugeGram_lipschitz (θ 0)).lipschitzOnWith hqLip hf scalarRankTwoDomain_forward hfixed
      (by simpa only [hqfixed] using hinverse)
  simp only [gaugeGram_tail, hGram] at hxU hxV hhfix
  exact ⟨h, U, V, L, hU, hxU, hV, hxV, hhfix,
    fun R hR => (hmap hR).1, hright, hinj, hLip⟩



theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (K : Set (Matrix (Fin 4) (Fin 4) ℝ)),
  GC4.IsLegalOrbit R →
  (¬ ∃ X : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds X)) →
  (K = FPC.A ∨
    ∃ S ∈ GC4.isolatedFixedPoints, K = {S}) →
  (∃ X ∈ GC4.clusterSet R, X ∈ K) →
  ∃ V₀ : Set (Matrix (Fin 4) (Fin 4) ℝ),
    IsOpen V₀ ∧ K ⊆ V₀ ∧
    ∀ V : Set (Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen V → K ⊆ V → V ⊆ V₀ →
      ∃ U₀ : Set (Matrix (Fin 4) (Fin 4) ℝ),
        IsOpen U₀ ∧ K ⊆ U₀ ∧ closure U₀ ⊆ V ∧
        ∀ U : Set (Matrix (Fin 4) (Fin 4) ℝ),
          IsOpen U → K ⊆ U → U ⊆ U₀ →
          U ⊆ V → closure U ⊆ V →
          ∃ L : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
            (∀ m : ℕ, L m ∈ GC4.clusterSet R) ∧
            (∀ m : ℕ, 1 ≤ m → pearson (L m) = L (m - 1)) ∧
            (∀ m : ℕ, 1 ≤ m → L m ∈ closure U) ∧
            L 0 ∈ V \ U ∧
            pearson (L 0) ≠ L 0 ∧
            GC4.IsFirstExitPoint R K U (L 0) := by
  apply solution_of_scalar_retention
  apply scalar_retention_from_relative_local_inverses
  intro A hA
  exact scalar_family_pointwise_local_inverse A hA

end FixedPoints.Proofs.GC4.backward_chains_from_first_exits
