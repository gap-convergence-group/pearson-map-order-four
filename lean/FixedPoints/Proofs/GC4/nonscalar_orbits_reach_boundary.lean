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
import FixedPoints.Cards.GC4.boundary_capture
import FixedPoints.Cards.GC4.condition_number_diverges
import FixedPoints.Cards.GC4.properties_cluster_set
import FixedPoints.Cards.GC4.capture_lower_rank_cluster_points
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.nonscalar_orbits_reach_boundary

open FixedPoints.Proofs.GC4.representation_over_regular_simplex
open FixedPoints.Proofs.GC4.condition_number_does_not_decrease

noncomputable def liftedMetric (X : Matrix (Fin 4) (Fin 3) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((3 / 4 : ℝ) • Xᵀ) * (diagonal w * R * diagonal w) *
    ((3 / 4 : ℝ) • Xᵀ)ᵀ

lemma liftedMetric_continuous (X : Matrix (Fin 4) (Fin 3) ℝ) :
    Continuous (fun p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) =>
      liftedMetric X p.1 p.2) := by
  unfold liftedMetric
  fun_prop

lemma liftedMetric_properties (X : Matrix (Fin 4) (Fin 3) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsSimplexMetric X R M) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (hker : R *ᵥ w = 0) :
    IsSimplexMetric X R (liftedMetric X R w) ∧
      conditionNumber (liftedMetric X R w) = conditionNumber M := by
  obtain ⟨t, ht⟩ := metric_kernel X R M hM w hker
  have htne : t ≠ 0 := by
    intro hz
    have h := hw 0
    rw [ht 0, hz, zero_mul] at h
    exact (lt_irrefl 0) h
  have hB : diagonal w * R * diagonal w = t ^ 2 • (X * M * Xᵀ) := by
    ext i j
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      ht, metric_unnormalize X R M hM i j]
    ring
  let A := (3 / 4 : ℝ) • Xᵀ
  have ha : A * X = 1 := simplex_left_inverse X hM.1
  have hat : Xᵀ * Aᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose ha
  have hrec : A * (X * M * Xᵀ) * Aᵀ = M := by
    calc
      A * (X * M * Xᵀ) * Aᵀ = (A * X) * M * (Xᵀ * Aᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = M := by rw [ha, hat, Matrix.one_mul, Matrix.mul_one]
  have hscale : liftedMetric X R w = t ^ 2 • M := by
    unfold liftedMetric
    rw [hB, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun B => t ^ 2 • B) hrec
  have hmetric : IsSimplexMetric X R (liftedMetric X R w) := by
    rw [hscale]
    exact FixedPoints.Proofs.GC4.condition_number_diverges.metric_scale_pos
      X R M hM (t ^ 2) (sq_pos_of_ne_zero htne)
  exact ⟨hmetric, condition_scale M (liftedMetric X R w) hM.2.1 hmetric.2.1
    (t ^ 2) (sq_pos_of_ne_zero htne) hscale⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma reaches_boundary (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Matrix (Fin 4) (Fin 3) ℝ) (M : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : IsLegalOrbit R) (hM : ∀ k, IsSimplexMetric X (R k) (M k))
    (hdiv : Tendsto (fun k => conditionNumber (M k)) atTop atTop) :
    ApproachesLowerDimBoundary R 4 := by
  intro L hL
  by_cases hlow : L.rank ≤ 2
  · exact Or.inl hlow
  have hr : L.rank = 3 := by
    have := (FixedPoints.GC4.properties_cluster_set R hR).2.2.2 L hL
    omega
  obtain ⟨φ, hφ, hlim⟩ := FixedPoints.Proofs.GC4.capture_at_q.subseq_of_mem hL
  let v : ℕ → Fin 4 → ℝ := fun k i => Real.sqrt ((X * M k * Xᵀ) i i)
  have hvpos : ∀ k i, 0 < v k i := fun k i =>
    metric_diag_pos X (hM k).1 (M k) (hM k).2.1 i
  have hvker : ∀ k, R k *ᵥ v k = 0 := fun k =>
    metric_norm_kernel X (R k) (M k) (hM k)
  have hvne : ∀ k, v k ≠ 0 := by
    intro k hz
    have h := hvpos k 0
    rw [hz] at h
    exact (lt_irrefl 0) h
  have hone : ones 4 ≠ 0 := by
    intro hz
    have h := congrFun hz 0
    norm_num [ones] at h
  have hsign : ∀ k i,
      (0 < v k i ↔ 0 < ones 4 i) ∧ (v k i < 0 ↔ ones 4 i < 0) := by
    intro k i
    simp [ones, hvpos k i, not_lt_of_ge (hvpos k i).le]
  obtain ⟨u, χ, hχ, hunorm, huker, hunn, _, _, hlimu⟩ :=
    FixedPoints.Proofs.GC4.capture_at_q.limit_kernel R v (ones 4) hone hvker hsign hlim
  have hnn : ∀ i, 0 ≤ u i := fun i => hunn i (by norm_num [ones])
  have hune : u ≠ 0 := by
    intro hz
    simp [hz] at hunorm
  have hnotpos : ¬ ∀ i, 0 < u i := by
    intro hpos
    have hnat := FixedPoints.Proofs.GC4.convergence_antipodal_sector.cluster_natural R hR L hL
    obtain ⟨B, hB⟩ := metric_exists X L (hM 0).1 ⟨hnat.1, hnat.2.1⟩ hr u hpos huker
    have hlimitpd := (liftedMetric_properties X L B hB u hpos huker).1.2.1
    let w : ℕ → Fin 4 → ℝ := fun j => ‖v (φ (χ j))‖⁻¹ • v (φ (χ j))
    let N : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun j => liftedMetric X (R (φ (χ j))) (w j)
    have hwpos : ∀ j i, 0 < w j i := by
      intro j i
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hvne _))) (hvpos _ i)
    have hwker : ∀ j, R (φ (χ j)) *ᵥ w j = 0 := by
      intro j
      simp only [w, mulVec_smul, hvker, smul_zero]
    have hN := fun j => liftedMetric_properties X (R (φ (χ j))) (M (φ (χ j)))
      (hM _) (w j) (hwpos j) (hwker j)
    have hlimR : Tendsto (fun j => R (φ (χ j))) atTop (𝓝 L) :=
      hlim.comp hχ.tendsto_atTop
    have hpair : Tendsto (fun j => (R (φ (χ j)), w j)) atTop (𝓝 (L, u)) :=
      hlimR.prodMk_nhds hlimu
    have hlift := ((liftedMetric_continuous X).tendsto (L, u)).comp hpair
    have hNlim : Tendsto N atTop (𝓝 (liftedMetric X L u)) := by
      simp only [Function.comp_def] at hlift
      exact hlift
    have hcond := FixedPoints.Proofs.GC4.condition_number_diverges.condition_tendsto
      N (liftedMetric X L u) (fun j => (hN j).1.2.1) hlimitpd hNlim
    have hcond_eq : (fun j => conditionNumber (N j)) =
        (fun j => conditionNumber (M (φ (χ j)))) := funext (fun j => (hN j).2)
    rw [hcond_eq] at hcond
    exact not_tendsto_nhds_of_tendsto_atTop
      (hdiv.comp (hφ.comp hχ).tendsto_atTop) _ hcond
  refine Or.inr ⟨hr, u, hune, huker, hnn, ?_⟩
  have hproper : {i : Fin 4 | 0 < u i} ≠ Set.univ := by
    intro he
    apply hnotpos
    intro i
    change i ∈ {i : Fin 4 | 0 < u i}
    exact he.symm ▸ Set.mem_univ i
  simpa using Set.ncard_lt_card hproper

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
  (X : Matrix (Fin 4) (Fin 3) ℝ)
  (M : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k : ℕ, GC4.IsSimplexMetric X (R k) (M k)) →
  (¬ ∃ c : ℝ, M 0 = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) →
  Tendsto (fun k : ℕ => GC4.conditionNumber (M k)) atTop atTop →
  GC4.ApproachesLowerDimBoundary R 4 ∧
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  intro R X M hR hM _ hdiv
  have hb := reaches_boundary R X M hR hM hdiv
  refine ⟨hb, ?_⟩
  obtain ⟨L, hL⟩ := (FixedPoints.GC4.properties_cluster_set R hR).1
  rcases hb L hL with hlow | ⟨hr, w, hw, hker, hnn, hcard⟩
  · exact FixedPoints.GC4.capture_lower_rank_cluster_points R hR (Or.inl ⟨L, hL, hlow⟩)
  apply FixedPoints.GC4.boundary_capture R hR
  refine ⟨L, hL, hr, w, {i | 0 < w i}.ncard, hw, hker, ⟨hnn, rfl⟩, ?_⟩
  by_contra hz
  push Not at hz
  have he : {i : Fin 4 | 0 < w i} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lt_of_le_of_ne (hnn i) (Ne.symm (hz i))
  rw [he] at hcard
  norm_num at hcard

end FixedPoints.Proofs.GC4.nonscalar_orbits_reach_boundary
