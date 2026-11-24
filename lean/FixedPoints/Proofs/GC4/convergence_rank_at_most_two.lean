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
import FixedPoints.Cards.GC4.planar_representation_rank_at_most_two
import FixedPoints.Cards.GC4.boundary_principle
import FixedPoints.Cards.GC4.f_takes_values_k4
import FixedPoints.Cards.GC4.k4_compact_invariant
import FixedPoints.Cards.GC4.cluster_set_forward_invariant
import FixedPoints.Cards.GC4.rank_cluster_set
import FixedPoints.Cards.CFP.classification_count_rank_one_fixed_points
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.GC4.singular_metric_limit
import FixedPoints.Cards.GC4.row_transformation_under_pearson_map
import FixedPoints.Cards.GC4.update_simplex_metric
import FixedPoints.Cards.GC4.other_fixed_points_rank_at_most_two
import FixedPoints.Cards.GC4.mu_tends_zero_along_orbits
import FixedPoints.Cards.FPC.complete_four_dimensional_fixed_point_classification
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.FPC.six_antipodal_correlated_pair_fixed_points
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
import FixedPoints.Cards.FPC.complete_classification_dimensions_two_through_four
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.convergence_rank_at_most_two


lemma fixed_of_pearson (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : NaturalDomain M) (hf : pearson M = M) : M ∈ FixedPointSet 4 := by
  refine ⟨hM, ?_⟩
  have hpos : ∀ i, rowLen M i ≠ 0 := fun i =>
    (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) M hM i).ne'
  ext i j
  have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) hf
  simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  field_simp [hpos] at h
  nlinarith only [h]

lemma stationary_tail (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (n : ℕ) (hf : pearson (R n) = R n) :
    Tendsto R atTop (nhds (R n)) := by
  have heq : ∀ k, R (n + k) = R n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.add_succ, hR.2, ih, hf]
  apply (tendsto_add_atTop_iff_nat n).mp
  simpa only [Nat.add_comm, heq] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => R n) atTop (nhds (R n)))

lemma rank_positive (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hd : ∀ i, M i i = 1) : 1 ≤ M.rank := by
  have heq : M.submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    simp [Matrix.submatrix_apply, hd, Matrix.one_apply, Subsingleton.elim i j]
  have hle := M.rank_submatrix_le (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
  simpa only [heq, Matrix.rank_one, Fintype.card_fin] using hle

lemma rank_one_stationary (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : NaturalDomain M) (hr : M.rank = 1) : pearson M = M := by
  have hc := FixedPoints.CFP.classification_count_rank_one_fixed_points 4 (by norm_num)
  obtain ⟨s, hs, hMs⟩ := (hc.1 M).mp ⟨hM.1, hM.2.1, hr⟩
  subst M
  exact (hc.2.1 s hs).2 hM

lemma limit_fixed (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hlim : Tendsto R atTop (nhds L)) : L ∈ FixedPointSet 4 := by
  have htail : ∀ᶠ k in atTop, R k ∈ K4 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hR.2]
    exact FixedPoints.GC4.f_takes_values_k4 (R n) (hR.1 n)
  have hLK : L ∈ K4 :=
    (FixedPoints.GC4.k4_compact_invariant L).1.isClosed.mem_of_tendsto hlim htail
  have hnat : NaturalDomain L := by
    refine ⟨hLK.1.1, hLK.1.2, ?_⟩
    obtain ⟨i, j, _, hij⟩ := hLK.2
    intro heq
    rw [heq] at hij
    norm_num [onesMat] at hij
  have hc := (FixedPoints.GC4.cluster_set_forward_invariant R hR).2.1
  have hflim : Tendsto (fun k => pearson (R k)) atTop (nhds (pearson L)) :=
    (show Tendsto pearson (nhdsWithin L K4) (nhds (pearson L)) from hc L hLK).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, htail⟩)
  have hshift : Tendsto (fun k => R (k + 1)) atTop (nhds L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hf : pearson L = L := by
    apply tendsto_nhds_unique hflim
    simpa only [hR.2] using hshift
  exact fixed_of_pearson L hnat hf

lemma cluster_planar (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ k, (R k).rank ≤ 2)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L ∈ clusterSet R) :
    ∃ Y : Matrix (Fin 4) (Fin 2) ℝ, AreGramVectors L Y := by
  have hc : IsClosed {M : Matrix (Fin 4) (Fin 4) ℝ | M.rank ≤ 2} :=
    (FixedPoints.GC4.rank_cluster_set R hR).2.2.1.isClosed_preimage 2
  have hrL : L.rank ≤ 2 := by
    apply closure_minimal (t := {M : Matrix (Fin 4) (Fin 4) ℝ | M.rank ≤ 2})
      (s := R '' Set.Ici 0) ?_ hc (Set.mem_iInter.mp hL 0)
    rintro _ ⟨k, _, rfl⟩
    exact hr k
  have hLK : L ∈ K4 := by
    apply closure_minimal (s := R '' Set.Ici 1) ?_
      (FixedPoints.GC4.k4_compact_invariant L).1.isClosed (Set.mem_iInter.mp hL 1)
    rintro _ ⟨k, hk, rfl⟩
    change 1 ≤ k at hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hR.2]
    exact FixedPoints.GC4.f_takes_values_k4 (R n) (hR.1 n)
  exact FixedPoints.GC4.planar_representation_rank_at_most_two L hLK.1 hrL

lemma convergence_of_boundary (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ k, (R k).rank = 2)
    (hb : ∀ L ∈ clusterSet R,
      ∃ (Y : Matrix (Fin 4) (Fin 2) ℝ)
        (ℓ₁ ℓ₂ : Submodule ℝ (Fin 2 → ℝ)),
        AreGramVectors L Y ∧ IsPlanarLine ℓ₁ ∧ IsPlanarLine ℓ₂ ∧
        ∀ i : Fin 4, Y i ∈ ℓ₁ ∨ Y i ∈ ℓ₂) :
    ∃ L ∈ FixedPointSet 4, Tendsto R atTop (nhds L) := by
  obtain ⟨L, hL⟩ := FixedPoints.GC4.boundary_principle R hR hr hb
  exact ⟨L, limit_fixed R hR L hL, hL⟩

lemma four_variance_upper (x : Fin 4 → ℝ) (c : ℝ)
    (hx : ∀ i, c ≤ x i ∧ x i ≤ 1) :
    (∑ i, x i ^ 2) - (∑ i, x i) ^ 2 / 4 ≤ (1 - c) ^ 2 := by
  have hprod (i : Fin 4) := mul_nonneg (sub_nonneg.mpr (hx i).1)
    (sub_nonneg.mpr (hx i).2)
  simp only [Fin.sum_univ_four]
  nlinarith [hprod 0, hprod 1, hprod 2, hprod 3,
    sq_nonneg (x 0 + x 1 + x 2 + x 3 - 2 * (1 + c))]

lemma four_variance_extremes (y : Fin 4 → ℝ) (s : ℝ)
    (h0 : y 0 = s) (h1 : y 1 = -s) :
    2 * s ^ 2 ≤ (∑ i, y i ^ 2) - (∑ i, y i) ^ 2 / 4 := by
  simp only [Fin.sum_univ_four, h0, h1]
  nlinarith [sq_nonneg (y 2 - y 3), sq_nonneg (y 2 + y 3)]

lemma halfplane_scatter_ratio (c s a C : ℝ)
    (hc : 0 < c) (hs : 0 < s) (hunit : c ^ 2 + s ^ 2 = 1)
    (ha : a ≤ (1 - c) ^ 2) (hC : 2 * s ^ 2 ≤ C) :
    a / C ≤ 1 / 2 := by
  have hc1 : c < 1 := by nlinarith [sq_pos_of_pos hs]
  have hCpos : 0 < C := by nlinarith [sq_pos_of_pos hs]
  apply (div_le_iff₀ hCpos).mpr
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1.le)]

lemma halfplane_numerator_negative (c s a C : ℝ)
    (hc : 0 < c) (hs : 0 < s) (hunit : c ^ 2 + s ^ 2 = 1)
    (ha : a ≤ (1 - c) ^ 2) (hC : 2 * s ^ 2 ≤ C) :
    c ^ 2 * a - s ^ 2 * C < 0 := by
  have hc1 : c < 1 := by nlinarith [sq_pos_of_pos hs]
  have hcp : 0 < 1 - c := sub_pos.mpr hc1
  have hsp : 0 < s ^ 2 := sq_pos_of_pos hs
  have hprod := mul_le_mul_of_nonneg_left ha (sq_nonneg c)
  have hprodC := mul_le_mul_of_nonneg_left hC hsp.le
  have hfactor : 0 < (1 - c) ^ 2 * (c ^ 2 + 4 * c + 2) :=
    mul_pos (sq_pos_of_pos hcp) (by positivity)
  nlinarith [hfactor]

lemma halfplane_angle_bound (A B d : ℝ)
    (hA : 0 ≤ A) (hAB : A < B) (hd : 0 < d) (hdAB : d ≤ A + B) :
    (1 + (A - B) / d) / (1 - (A - B) / d) ≤ A / B := by
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  have hden : 0 < 1 - (A - B) / d := by
    have hn : (A - B) / d < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hAB) hd
    linarith
  apply (div_le_div_iff₀ hden hB).mpr
  have hh := mul_nonneg (sub_nonneg.mpr hdAB) (sub_nonneg.mpr hAB.le)
  field_simp
  nlinarith

lemma halfplane_contraction (c s a C b : ℝ)
    (hc : 0 < c) (hs : 0 < s) (hunit : c ^ 2 + s ^ 2 = 1)
    (ha0 : 0 < a) (ha : a ≤ (1 - c) ^ 2) (hC : 2 * s ^ 2 ≤ C)
    (hdet : 0 < a * C - b ^ 2) :
    let r := (c ^ 2 * a - s ^ 2 * C) /
      Real.sqrt ((c ^ 2 * a + s ^ 2 * C) ^ 2 - 4 * c ^ 2 * s ^ 2 * b ^ 2)
    (1 + r) / (1 - r) ≤ (c ^ 2 / s ^ 2) / 2 := by
  dsimp only
  have hC0 : 0 < C := by nlinarith [sq_pos_of_pos hs]
  have hA : 0 < c ^ 2 * a := mul_pos (sq_pos_of_pos hc) ha0
  have hB : 0 < s ^ 2 * C := mul_pos (sq_pos_of_pos hs) hC0
  have hAB := halfplane_numerator_negative c s a C hc hs hunit ha hC
  have hdisc : 0 < (c ^ 2 * a + s ^ 2 * C) ^ 2 - 4 * c ^ 2 * s ^ 2 * b ^ 2 := by
    have hp : 0 < 4 * c ^ 2 * s ^ 2 * (a * C - b ^ 2) := by positivity
    nlinarith [sq_nonneg (c ^ 2 * a - s ^ 2 * C)]
  have hroot : Real.sqrt ((c ^ 2 * a + s ^ 2 * C) ^ 2 - 4 * c ^ 2 * s ^ 2 * b ^ 2)
      ≤ c ^ 2 * a + s ^ 2 * C := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c) (sq_nonneg s)) (sq_nonneg b)]
  calc
    _ ≤ (c ^ 2 * a) / (s ^ 2 * C) :=
      halfplane_angle_bound _ _ _ hA.le (by linarith) (Real.sqrt_pos.mpr hdisc) hroot
    _ = (c ^ 2 / s ^ 2) * (a / C) := by ring
    _ ≤ (c ^ 2 / s ^ 2) * (1 / 2) := mul_le_mul_of_nonneg_left
      (halfplane_scatter_ratio c s a C hc hs hunit ha hC) (by positivity)
    _ = _ := by ring


lemma gram_line_of_corr_square (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin 2) ℝ) (hY : AreGramVectors R Y)
    (i p : Fin 4) (hsq : R i p ^ 2 = 1) :
    Y i ∈ Submodule.span ℝ {Y p} := by
  have hu (j : Fin 4) : Y j ⬝ᵥ Y j = 1 := by
    simpa [dotProduct, pow_two] using hY.2 j
  have hij : Y i ⬝ᵥ Y p = R i p := by rw [hY.1]; rfl
  have hji : Y p ⬝ᵥ Y i = R i p := by rw [dotProduct_comm]; exact hij
  have hz : Y i - R i p • Y p = 0 := by
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      hu, hij, hji, smul_eq_mul]
    nlinarith [hsq]
  exact Submodule.mem_span_singleton.mpr ⟨R i p, (sub_eq_zero.mp hz).symm⟩

lemma planar_bilinear_discriminant (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.IsHermitian) (x y : Fin 2 → ℝ) :
    (x ⬝ᵥ M *ᵥ x) * (y ⬝ᵥ M *ᵥ y) - (x ⬝ᵥ M *ᵥ y) ^ 2 =
      M.det * (x 0 * y 1 - x 1 * y 0) ^ 2 := by
  have hs : M 1 0 = M 0 1 := by simpa using hM.apply 0 1
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.det_fin_two, hs]
  ring

lemma metric_corr_square_of_cross (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hm : IsPlanarMetric X R M) (i j : Fin 4)
    (hc : X i 0 * X j 1 - X i 1 * X j 0 = 0) : R i j ^ 2 = 1 := by
  have hn (k : Fin 4) : X k ≠ 0 := by
    intro hz
    have hu := hm.2.1 k
    simp [hz] at hu
  have hp (k : Fin 4) : 0 < X k ⬝ᵥ M *ᵥ X k := by
    simpa using hm.2.2.1.dotProduct_mulVec_pos (hn k)
  have hsq := FixedPoints.Proofs.GC4.singular_metric_limit.metric_sq X R M hm i j
  have hd := planar_bilinear_discriminant M hm.2.2.1.isHermitian (X i) (X j)
  rw [hc, zero_pow (by norm_num), mul_zero, sub_eq_zero] at hd
  rw [← hd] at hsq
  apply (mul_right_cancel₀ (mul_ne_zero (hp i).ne' (hp j).ne'))
  simpa only [one_mul, mul_assoc] using hsq

lemma general_singular_metric_limit
    (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hm : ∀ n, IsPlanarMetric X (R n) (M n))
    (Mlim : Matrix (Fin 2) (Fin 2) ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin 2) ℝ) (hY : AreGramVectors L Y)
    (hM : Tendsto M atTop (nhds Mlim)) (hR : Tendsto R atTop (nhds L))
    (ht : Mlim.trace = 1) (hd : Mlim.det = 0) :
    ∃ L₁ L₂ : Submodule ℝ (Fin 2 → ℝ),
      IsPlanarLine L₁ ∧ IsPlanarLine L₂ ∧
      ∀ i, Y i ∈ L₁ ∨ Y i ∈ L₂ := by
  classical
  have hMp : Mlim.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hM
    (Eventually.of_forall fun n => (hm n).2.2.1.posSemidef)
  let q : Fin 4 → ℝ := fun i => X i ⬝ᵥ Mlim *ᵥ X i
  have hzero (i j : Fin 4) (hi : q i = 0) (hj : q j = 0) : L i j ^ 2 = 1 := by
    have hi' : Mlim *ᵥ X i = 0 := hMp.dotProduct_mulVec_zero_iff.mp (by simpa [q] using hi)
    have hj' : Mlim *ᵥ X j = 0 := hMp.dotProduct_mulVec_zero_iff.mp (by simpa [q] using hj)
    have hc := FixedPoints.Proofs.GC4.singular_metric_limit.kernel_cross Mlim ht
      (X i) (X j) hi' hj'
    have hlim : Tendsto (fun n => R n i j ^ 2) atTop (nhds (L i j ^ 2)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR i) j).pow 2
    have he : (fun n => R n i j ^ 2) = (fun _ : ℕ => (1 : ℝ)) :=
      funext fun n => metric_corr_square_of_cross X (R n) (M n) (hm n) i j hc
    rw [he] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hnonzero (i j : Fin 4) (hi : q i ≠ 0) (hj : q j ≠ 0) : L i j ^ 2 = 1 :=
    FixedPoints.Proofs.GC4.singular_metric_limit.metric_limit_sq
      X R M hm Mlim L hM hR hd hMp.isHermitian i j hi hj
  obtain ⟨p, hp⟩ : ∃ p : Fin 4, ∀ i, q i ≠ 0 → L i p ^ 2 = 1 := by
    by_cases h : ∃ p, q p ≠ 0
    · obtain ⟨p, hp⟩ := h
      exact ⟨p, fun i hi => hnonzero i p hi hp⟩
    · exact ⟨0, fun i hi => (h ⟨i, hi⟩).elim⟩
  obtain ⟨e, he⟩ : ∃ e : Fin 4, ∀ i, q i = 0 → L i e ^ 2 = 1 := by
    by_cases h : ∃ e, q e = 0
    · obtain ⟨e, he⟩ := h
      exact ⟨e, fun i hi => hzero i e hi he⟩
    · exact ⟨0, fun i hi => (h ⟨i, hi⟩).elim⟩
  have hyne (i : Fin 4) : Y i ≠ 0 := by
    intro hz
    have hu := hY.2 i
    simp [hz] at hu
  refine ⟨Submodule.span ℝ {Y p}, Submodule.span ℝ {Y e},
    finrank_span_singleton (hyne p), finrank_span_singleton (hyne e), ?_⟩
  intro i
  by_cases hi : q i = 0
  · exact Or.inr (gram_line_of_corr_square L Y hY i e (he i hi))
  · exact Or.inl (gram_line_of_corr_square L Y hY i p (hp i hi))


lemma scatter_posSemidef (Y : Matrix (Fin 4) (Fin 2) ℝ) :
    (gramScatter Y).PosSemidef := by
  simpa only [gramScatter, conjTranspose_eq_transpose_of_trivial] using
    FixedPoints.Proofs.GC4.row_transformation_under_pearson_map.centering_four_posSemidef.conjTranspose_mul_mul_same Y

lemma scatter_posDef_of_next_rank_two (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin 2) ℝ) (hY : AreGramVectors R Y)
    (hr : (pearson R).rank = 2) : (gramScatter Y).PosDef := by
  have heq : pearson R =
      (diagonal (fun i => (rowLen R i)⁻¹) * Y) * gramScatter Y *
        (Yᵀ * diagonal (fun i => (rowLen R i)⁻¹)) := by
    rw [pearson, hY.1]
    simp only [gramScatter, Matrix.mul_assoc]
  have hle : 2 ≤ (gramScatter Y).rank := by
    calc
      2 = (pearson R).rank := hr.symm
      _ = ((diagonal (fun i => (rowLen R i)⁻¹) * Y) * gramScatter Y *
        (Yᵀ * diagonal (fun i => (rowLen R i)⁻¹))).rank := congrArg Matrix.rank heq
      _ ≤ (gramScatter Y).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hrS : (gramScatter Y).rank = 2 := by
    have hupper := Matrix.rank_le_card_width (gramScatter Y)
    simp only [Fintype.card_fin] at hupper
    omega
  apply (scatter_posSemidef Y).posDef_iff_mulVec_injective.mpr
  apply Matrix.mulVec_injective_iff.mpr
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Set.finrank, ← Matrix.rank_eq_finrank_span_cols, hrS]
  simp

lemma gram_rank_two (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin 2) ℝ) (hY : AreGramVectors R Y)
    (hr : R.rank = 2) : Y.rank = 2 := by
  simpa only [hY.1, Matrix.rank_self_mul_transpose] using hr


lemma planar_posDef_of_rank_two (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.PosSemidef) (hr : M.rank = 2) : M.PosDef := by
  apply hM.posDef_iff_mulVec_injective.mpr
  apply Matrix.mulVec_injective_iff.mpr
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Set.finrank, ← Matrix.rank_eq_finrank_span_cols, hr]
  simp

lemma matrix_metric_entry (X : Matrix (Fin 4) (Fin 2) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 4) :
    (X * M * Xᵀ) i j = X i ⬝ᵥ M *ᵥ X j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma planar_metric_matrix (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : IsPlanarMetric X R M) :
    R = diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) *
      (X * M * Xᵀ) * diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) := by
  ext i j
  rw [h.2.2.2 i j]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, matrix_metric_entry]
  ring

lemma planar_metric_diag_pos (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : IsPlanarMetric X R M) (i : Fin 4) :
    0 < Real.sqrt ((X * M * Xᵀ) i i) := by
  apply Real.sqrt_pos.mpr
  rw [matrix_metric_entry]
  have hne : X i ≠ 0 := by
    intro heq
    have hi := h.2.1 i
    simp only [heq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero] at hi
    norm_num at hi
  simpa only [star_trivial] using h.2.2.1.dotProduct_mulVec_pos hne

lemma planar_metric_update (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : IsPlanarMetric X R M) (hr : (pearson R).rank = 2) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℝ, IsPlanarMetric X (pearson R) N := by
  let d : Fin 4 → ℝ := fun i => Real.sqrt ((X * M * Xᵀ) i i)
  have hd : ∀ i, 0 < d i := planar_metric_diag_pos X R M h
  let A := diagonal (fun i => (d i)⁻¹) * X
  let N := M * gramScatter A * M
  let B := X * N * Xᵀ
  have hC : (gramScatter A).PosSemidef := scatter_posSemidef A
  have hNpsd : N.PosSemidef := by
    have hh := hC.conjTranspose_mul_mul_same M
    simpa only [conjTranspose_eq_transpose_of_trivial,
      show Mᵀ = M from h.2.2.1.isHermitian.eq] using hh
  have ht : R * H 4 * R = diagonal (fun i => (d i)⁻¹) * B *
      diagonal (fun i => (d i)⁻¹) := by
    rw [planar_metric_matrix X R M h]
    simp only [B, N, gramScatter, A, d, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  have hs (i : Fin 4) : (rowLen R i)⁻¹ * (d i)⁻¹ = (Real.sqrt (B i i))⁻¹ := by
    change (Real.sqrt ((R * H 4 * R) i i))⁻¹ * (d i)⁻¹ = _
    rw [ht]
    simp only [diagonal_mul, mul_diagonal]
    exact FixedPoints.Proofs.GC4.update_simplex_metric.inv_sqrt_scale (d i) (B i i) (hd i)
  have hp : pearson R = diagonal (fun i => (Real.sqrt (B i i))⁻¹) * B *
      diagonal (fun i => (Real.sqrt (B i i))⁻¹) := by
    rw [pearson, ht]
    ext i j
    simp only [diagonal_mul, mul_diagonal]
    calc
      (rowLen R i)⁻¹ * ((d i)⁻¹ * B i j * (d j)⁻¹) * (rowLen R j)⁻¹ =
          ((rowLen R i)⁻¹ * (d i)⁻¹) * B i j *
            ((rowLen R j)⁻¹ * (d j)⁻¹) := by ring
      _ = _ := by rw [hs i, hs j]
  have hNr : N.rank = 2 := by
    have hle : (pearson R).rank ≤ N.rank := by
      rw [hp]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
    have hupper := Matrix.rank_le_card_width N
    simp only [Fintype.card_fin] at hupper
    omega
  refine ⟨N, h.1, h.2.1, planar_posDef_of_rank_two N hNpsd hNr, ?_⟩
  intro i j
  rw [hp]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, B, matrix_metric_entry]
  ring


lemma planar_metric_smul (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : IsPlanarMetric X R M) (c : ℝ) (hc : 0 < c) :
    IsPlanarMetric X R (c • M) := by
  refine ⟨h.1, h.2.1, h.2.2.1.smul hc, ?_⟩
  intro i j
  rw [h.2.2.2 i j]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, Real.sqrt_mul hc.le]
  rw [show (Real.sqrt c * Real.sqrt (X i ⬝ᵥ M *ᵥ X i)) *
      (Real.sqrt c * Real.sqrt (X j ⬝ᵥ M *ᵥ X j)) =
      c * (Real.sqrt (X i ⬝ᵥ M *ᵥ X i) * Real.sqrt (X j ⬝ᵥ M *ᵥ X j)) by
    calc
      _ = (Real.sqrt c * Real.sqrt c) *
          (Real.sqrt (X i ⬝ᵥ M *ᵥ X i) * Real.sqrt (X j ⬝ᵥ M *ᵥ X j)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hc.le]]
  rw [mul_div_mul_left _ _ hc.ne']

lemma planar_metric_normalize_trace (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : IsPlanarMetric X R M) :
    IsPlanarMetric X R (M.trace⁻¹ • M) ∧ (M.trace⁻¹ • M).trace = 1 := by
  have ht : 0 < M.trace := h.2.2.1.trace_pos
  refine ⟨planar_metric_smul X R M h _ (inv_pos.mpr ht), ?_⟩
  simp only [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ ht.ne']

lemma planar_metric_initial (R : Matrix (Fin 4) (Fin 4) ℝ)
    (X : Matrix (Fin 4) (Fin 2) ℝ) (hX : AreGramVectors R X)
    (hr : R.rank = 2) : IsPlanarMetric X R 1 := by
  refine ⟨gram_rank_two R X hX hr, hX.2, Matrix.PosDef.one, ?_⟩
  intro i j
  have hunit (k : Fin 4) : X k ⬝ᵥ X k = 1 := by
    simpa only [dotProduct, pow_two] using hX.2 k
  simp only [Matrix.one_mulVec, hunit, Real.sqrt_one, mul_one, div_one]
  rw [hX.1]
  rfl

lemma planar_metric_orbit (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ n, (R n).rank = 2)
    (X : Matrix (Fin 4) (Fin 2) ℝ) (hX : AreGramVectors (R 0) X) :
    ∃ M : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      ∀ n, IsPlanarMetric X (R n) (M n) ∧ (M n).trace = 1 := by
  have hex : ∀ n, ∃ M : Matrix (Fin 2) (Fin 2) ℝ, IsPlanarMetric X (R n) M := by
    intro n
    induction n with
    | zero => exact ⟨1, planar_metric_initial (R 0) X hX (hr 0)⟩
    | succ n ih =>
      obtain ⟨M, hM⟩ := ih
      rw [hR.2]
      exact planar_metric_update X (R n) M hM (by rw [← hR.2]; exact hr (n + 1))
  choose M hM using hex
  refine ⟨fun n => (M n).trace⁻¹ • M n, ?_⟩
  intro n
  exact planar_metric_normalize_trace X (R n) (M n) (hM n)


open FixedPoints.Proofs.GC4.boundary_principle in
lemma convergence_of_two_line_initial
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ n, (R n).rank = 2)
    (Y₀ : Matrix (Fin 4) (Fin 2) ℝ) (hY₀ : AreGramVectors (R 0) Y₀)
    (L₁ L₂ : Submodule ℝ (Fin 2 → ℝ))
    (h₁ : IsPlanarLine L₁) (h₂ : IsPlanarLine L₂)
    (hall : ∀ i, Y₀ i ∈ L₁ ∨ Y₀ i ∈ L₂) :
    ∃ L ∈ FixedPointSet 4, Tendsto R atTop (nhds L) := by
  classical
  by_cases hsign : R 0 ∈ SignFixed
  · have hf := (FixedPoints.GC4.other_fixed_points_rank_at_most_two (R 0)).2.2 hsign
    exact ⟨R 0, fixed_of_pearson (R 0) (hR.1 0) hf.2.1,
      stationary_tail R hR 0 hf.2.1⟩
  obtain ⟨g, s, c, hg, hcl, hcu, hinit⟩ := two_line_encoding
    (R 0) Y₀ hY₀ L₁ L₂ h₁ h₂ hall (hR.1 0).2.2 hsign
  have htraj : ∀ n, ∃ t ∈ Set.Icc (-1 : ℝ) 1, R n = liftMat g s t := by
    intro n
    induction n with
    | zero => exact ⟨c, ⟨hcl.le, hcu.le⟩, hinit⟩
    | succ n ih =>
      obtain ⟨t, ht, hn⟩ := ih
      have hnat : NaturalDomain (liftMat g s t) := hn ▸ hR.1 n
      obtain ⟨ha, hb⟩ := lift_da_positive g s t hg hnat
      refine ⟨cfun (ca g s) (cb g s) (cg g s) t,
        cfun_mem_interval _ _ _ _ ha hb (coeff_gap g s).1, ?_⟩
      rw [hR.2, hn, lift_pearson g s t hg hnat]
  have hcclosed : IsClosed (liftMat g s '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image (lift_continuous g s)).isClosed
  apply convergence_of_boundary R hR hr
  intro L hL
  obtain ⟨Y, hY⟩ := cluster_planar R hR (fun n => (hr n).le) L hL
  have hLc : L ∈ liftMat g s '' Set.Icc (-1 : ℝ) 1 := by
    apply closure_minimal (s := R '' Set.Ici 0) ?_ hcclosed (Set.mem_iInter.mp hL 0)
    rintro _ ⟨n, _, rfl⟩
    obtain ⟨t, ht, heq⟩ := htraj n
    exact ⟨t, ht, heq.symm⟩
  obtain ⟨t, _, hLt⟩ := hLc
  obtain ⟨a, ha⟩ := hg 0
  obtain ⟨b, hb⟩ := hg 1
  have hsq (i j : Fin 4) (hij : g i = g j) : L i j ^ 2 = 1 := by
    rw [← hLt]
    simp only [liftMat, hij, ite_true, mul_one]
    rcases sg_sign (s i) with hi | hi <;> rcases sg_sign (s j) with hj | hj <;>
      norm_num [hi, hj]
  have hne (i : Fin 4) : Y i ≠ 0 := by
    intro hz
    have hu := hY.2 i
    simp [hz] at hu
  refine ⟨Y, Submodule.span ℝ {Y a}, Submodule.span ℝ {Y b}, hY,
    finrank_span_singleton (hne a), finrank_span_singleton (hne b), ?_⟩
  intro i
  by_cases hi : g i = 0
  · exact Or.inl (gram_line_of_corr_square L Y hY i a (hsq i a (hi.trans ha.symm)))
  · have hi1 : g i = 1 := by omega
    exact Or.inr (gram_line_of_corr_square L Y hY i b (hsq i b (hi1.trans hb.symm)))


lemma trace_one_entry_bound (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.PosSemidef) (ht : M.trace = 1) (i j : Fin 2) : |M i j| ≤ 1 := by
  have h0 : 0 ≤ M 0 0 := hM.diag_nonneg
  have h1 : 0 ≤ M 1 1 := hM.diag_nonneg
  have hsym : M 1 0 = M 0 1 := by simpa using hM.isHermitian.apply 0 1
  have hp := hM.dotProduct_mulVec_nonneg (![1,1] : Fin 2 → ℝ)
  have hn := hM.dotProduct_mulVec_nonneg (![1,-1] : Fin 2 → ℝ)
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht
  norm_num [dotProduct, mulVec, Fin.sum_univ_two, hsym] at hp hn
  fin_cases i <;> fin_cases j <;> norm_num only [Fin.zero_eta, Fin.mk_one, hsym] <;> rw [abs_le] <;> constructor <;> linarith

lemma trace_one_metrics_compact :
    IsCompact {M : Matrix (Fin 2) (Fin 2) ℝ | M.PosSemidef ∧ M.trace = 1} := by
  have hc : IsClosed {M : Matrix (Fin 2) (Fin 2) ℝ | M.PosSemidef ∧ M.trace = 1} :=
    Matrix.posSemidef_is_closed.inter
      (isClosed_eq (by unfold Matrix.trace; fun_prop) continuous_const)
  apply (isCompact_Icc : IsCompact
    (Set.Icc (fun _ _ : Fin 2 => (-1 : ℝ)) (fun _ _ : Fin 2 => (1 : ℝ)))).of_isClosed_subset hc
  intro M hM
  constructor
  · intro i j
    exact (abs_le.mp (trace_one_entry_bound M hM.1 hM.2 i j)).1
  · intro i j
    exact (abs_le.mp (trace_one_entry_bound M hM.1 hM.2 i j)).2

lemma convergence_of_singular_metrics
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ n, (R n).rank = 2)
    (X : Matrix (Fin 4) (Fin 2) ℝ)
    (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hm : ∀ n, IsPlanarMetric X (R n) (M n)) (ht : ∀ n, (M n).trace = 1)
    (hdet : Tendsto (fun n => (M n).det) atTop (nhds 0)) :
    ∃ L ∈ FixedPointSet 4, Tendsto R atTop (nhds L) := by
  apply convergence_of_boundary R hR hr
  intro L hL
  obtain ⟨Y, hY⟩ := cluster_planar R hR (fun n => (hr n).le) L hL
  let : FirstCountableTopology (Matrix (Fin 4) (Fin 4) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 4 → ℝ))
  let : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
  have hcl : MapClusterPt L atTop R :=
    mapClusterPt_atTop_iff_forall_mem_closure.mpr (Set.mem_iInter.mp hL)
  obtain ⟨φ, hφ, hφlim⟩ := hcl.tendsto_subseq
  obtain ⟨Mlim, hMlim, ψ, hψ, hψlim⟩ := trace_one_metrics_compact.tendsto_subseq
    (fun n => (show (M ∘ φ) n ∈ {A : Matrix (Fin 2) (Fin 2) ℝ |
      A.PosSemidef ∧ A.trace = 1} from ⟨(hm (φ n)).2.2.1.posSemidef, ht (φ n)⟩))
  have hdetlim : Mlim.det = 0 := by
    have hc : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => A.det) := by fun_prop
    have hh := (hc.tendsto Mlim).comp hψlim
    exact tendsto_nhds_unique hh (hdet.comp (hφ.comp hψ).tendsto_atTop)
  obtain ⟨L₁, L₂, h₁, h₂, hall⟩ := general_singular_metric_limit X
    (R ∘ φ ∘ ψ) (M ∘ φ ∘ ψ) (fun n => hm (φ (ψ n))) Mlim L Y hY
      hψlim (hφlim.comp hψ.tendsto_atTop) hMlim.2 hdetlim
  exact ⟨Y, L₁, L₂, hY, h₁, h₂, hall⟩


-- HALFPLANE-BEGIN
open FixedPoints.Proofs.GC4.convex_hull_contraction in
lemma cluster_simplex_kernel (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : Tendsto (R ∘ φ) atTop (nhds L)) :
    ∃ a ∈ stdSimplex ℝ (Fin 4), a ⬝ᵥ L *ᵥ a = 0 := by
  choose a ha hmin using (fun n => minimum_exists (R (φ n)))
  obtain ⟨b, hb, ψ, hψ, ht⟩ := (isCompact_stdSimplex ℝ (Fin 4)).tendsto_subseq ha
  refine ⟨b, hb, ?_⟩
  have hmu : Tendsto (fun n => mu (R (φ (ψ n)))) atTop (nhds 0) :=
    (FixedPoints.GC4.mu_tends_zero_along_orbits R hR).comp (hφ.comp hψ).tendsto_atTop
  have heq (n : ℕ) : mu (R (φ n)) ^ 2 = a n ⬝ᵥ R (φ n) *ᵥ a n := by
    rw [mu_eq (ha n) (hmin n), Real.sq_sqrt (quad_nonneg (hR.1 (φ n)).1 _)]
  have hzero : Tendsto (fun n => a (ψ n) ⬝ᵥ R (φ (ψ n)) *ᵥ a (ψ n))
      atTop (nhds 0) := by
    simpa only [heq, zero_pow (by norm_num : 2 ≠ 0)] using hmu.pow 2
  have hquad : Tendsto (fun n => a (ψ n) ⬝ᵥ R (φ (ψ n)) *ᵥ a (ψ n))
      atTop (nhds (b ⬝ᵥ L *ᵥ b)) := by
    have hc : Continuous (fun p : (Matrix (Fin 4) (Fin 4) ℝ) × (Fin 4 → ℝ) =>
        p.2 ⬝ᵥ p.1 *ᵥ p.2) :=
      continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
    exact (hc.tendsto (L, b)).comp ((hL.comp hψ.tendsto_atTop).prodMk_nhds ht)
  exact tendsto_nhds_unique hquad hzero

lemma planar_metric_limit (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hm : ∀ n, IsPlanarMetric X (R n) (M n))
    (L : Matrix (Fin 4) (Fin 4) ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ)
    (hR : Tendsto R atTop (nhds L)) (hM : Tendsto M atTop (nhds N))
    (hN : N.PosDef) : IsPlanarMetric X L N := by
  refine ⟨(hm 0).1, (hm 0).2.1, hN, ?_⟩
  have hne (i : Fin 4) : X i ≠ 0 := by
    intro hz
    have h := (hm 0).2.1 i
    simp [hz] at h
  have hp (i : Fin 4) : 0 < X i ⬝ᵥ N *ᵥ X i := by
    simpa only [star_trivial] using hN.dotProduct_mulVec_pos (hne i)
  have hc (x y : Fin 2 → ℝ) :
      Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => x ⬝ᵥ A *ᵥ y) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have hb (x y : Fin 2 → ℝ) := ((hc x y).tendsto N).comp hM
  intro i j
  have hr : Tendsto (fun n => R n i j) atTop (nhds (L i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR i) j
  apply tendsto_nhds_unique hr
  have hq := (hb (X i) (X j)).div
    (((hb (X i) (X i)).sqrt).mul ((hb (X j) (X j)).sqrt))
    (mul_ne_zero (Real.sqrt_pos.mpr (hp i)).ne' (Real.sqrt_pos.mpr (hp j)).ne')
  apply hq.congr'
  filter_upwards [] with n
  exact ((hm n).2.2.2 i j).symm

lemma halfplane_metric_quad_pos (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : IsPlanarMetric X R M) (u : Fin 2 → ℝ)
    (hu : ∀ i, 0 < X i ⬝ᵥ u) (a : Fin 4 → ℝ)
    (ha : a ∈ stdSimplex ℝ (Fin 4)) : 0 < a ⬝ᵥ R *ᵥ a := by
  let d : Fin 4 → ℝ := fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹
  let A := diagonal d * X
  have hd (i : Fin 4) : 0 < d i := inv_pos.mpr (planar_metric_diag_pos X R M hM i)
  have hrep : R = A * M * Aᵀ := by
    rw [planar_metric_matrix X R M hM]
    simp only [A, d, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  have hapos : ∃ i, 0 < a i := by
    by_contra! hh
    have hz : ∀ i, a i = 0 := fun i => le_antisymm (hh i) (ha.1 i)
    have hs := ha.2
    simp [hz] at hs
  have hv : Aᵀ *ᵥ a ≠ 0 := by
    intro hz
    have hdot : 0 < u ⬝ᵥ Aᵀ *ᵥ a := by
      rw [Matrix.dotProduct_transpose_mulVec]
      change 0 < ∑ i, a i * ((diagonal d * X) *ᵥ u) i
      simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (ha.1 i) (mul_nonneg (hd i).le (hu i).le)
      · obtain ⟨i, hi⟩ := hapos
        exact ⟨i, Finset.mem_univ _, mul_pos hi (mul_pos (hd i) (hu i))⟩
    rw [hz, dotProduct_zero] at hdot
    exact (lt_irrefl 0) hdot
  have hpos : 0 < (Aᵀ *ᵥ a) ⬝ᵥ M *ᵥ (Aᵀ *ᵥ a) := by
    simpa only [star_trivial] using hM.2.2.1.dotProduct_mulVec_pos hv
  rw [hrep, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact hpos

lemma halfplane_metric_limit_not_posDef
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (X : Matrix (Fin 4) (Fin 2) ℝ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hm : ∀ n, IsPlanarMetric X (R n) (M n))
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 < X i ⬝ᵥ u)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ)
    (hL : Tendsto (R ∘ φ) atTop (nhds L))
    (hN : Tendsto (M ∘ φ) atTop (nhds N)) : ¬ N.PosDef := by
  intro hp
  have hmetric := planar_metric_limit X (R ∘ φ) (M ∘ φ) (fun n => hm (φ n))
    L N hL hN hp
  obtain ⟨a, ha, hz⟩ := cluster_simplex_kernel R hR φ hφ L hL
  have hpos := halfplane_metric_quad_pos X L N hmetric u hu a ha
  rw [hz] at hpos
  exact (lt_irrefl 0) hpos


lemma convergence_of_halfplane_initial
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ n, (R n).rank = 2)
    (X : Matrix (Fin 4) (Fin 2) ℝ) (hX : AreGramVectors (R 0) X)
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 < X i ⬝ᵥ u) :
    ∃ L ∈ FixedPointSet 4, Tendsto R atTop (nhds L) := by
  obtain ⟨M, hm⟩ := planar_metric_orbit R hR hr X hX
  apply convergence_of_boundary R hR hr
  intro L hL
  obtain ⟨Y, hY⟩ := cluster_planar R hR (fun n => (hr n).le) L hL
  let : FirstCountableTopology (Matrix (Fin 4) (Fin 4) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 4 → ℝ))
  let : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
  have hcl : MapClusterPt L atTop R :=
    mapClusterPt_atTop_iff_forall_mem_closure.mpr (Set.mem_iInter.mp hL)
  obtain ⟨φ, hφ, hφlim⟩ := hcl.tendsto_subseq
  obtain ⟨Mlim, hMlim, ψ, hψ, hψlim⟩ := trace_one_metrics_compact.tendsto_subseq
    (fun n => (show (M ∘ φ) n ∈ {A : Matrix (Fin 2) (Fin 2) ℝ |
      A.PosSemidef ∧ A.trace = 1} from ⟨(hm (φ n)).1.2.2.1.posSemidef, (hm (φ n)).2⟩))
  have hnpos := halfplane_metric_limit_not_posDef R hR X M (fun n => (hm n).1)
    u hu (φ ∘ ψ) (hφ.comp hψ) L Mlim (hφlim.comp hψ.tendsto_atTop) hψlim
  have hdet : Mlim.det = 0 := by
    by_contra hn
    apply hnpos
    exact hMlim.1.posDef_iff_det_ne_zero.mpr hn
  obtain ⟨L₁, L₂, h₁, h₂, hall⟩ := general_singular_metric_limit X
    (R ∘ φ ∘ ψ) (M ∘ φ ∘ ψ) (fun n => (hm (φ (ψ n))).1) Mlim L Y hY
      hψlim (hφlim.comp hψ.tendsto_atTop) hMlim.2 hdet
  exact ⟨Y, L₁, L₂, hY, h₁, h₂, hall⟩


lemma opposite_pair_multiplier_ge_one (a b C : ℝ)
    (ha : 2 ≤ a) (hC : C ≤ 2) (hdet : 0 < a * C - b ^ 2) :
    1 ≤ a / Real.sqrt (a * C - b ^ 2) := by
  have ha0 : 0 ≤ a := by linarith
  have hs : 0 < Real.sqrt (a * C - b ^ 2) := Real.sqrt_pos.2 hdet
  apply (le_div_iff₀ hs).2
  simp only [one_mul]
  apply (Real.sqrt_le_iff).2
  constructor
  · exact ha0
  · nlinarith [mul_nonneg ha0 (sub_nonneg.2 hC), sq_nonneg b]

lemma identical_pair_numerator_lower (r c : ℝ) (hr : 0 ≤ r) (hc : 0 < c) :
    8 / 3 ≤ r * (c + r ^ 2 / c) + 3 * r ^ 4 - 4 * r ^ 2 + 3 := by
  have hbase : 2 * r ≤ c + r ^ 2 / c := by
    have h : (2*r-c)*c ≤ r^2 := by nlinarith [sq_nonneg (c-r)]
    have hh := (le_div_iff₀ hc).2 h
    linarith
  have hm := mul_le_mul_of_nonneg_left hbase hr
  nlinarith [sq_nonneg (r ^ 2 - 1 / 3)]

lemma identical_pair_denominator_sq_bound (r c : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hcr : 0 ≤ c+r) (hc : c ≤ 1) :
    2 * (1-r^2) * (c+r)^2 ≤ 27 / 8 := by
  have hprod : 0 ≤ (2*r-1)^2 * (4*r^2+12*r+11) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg r])
  have hs : (c+r)^2 ≤ (1+r)^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hs (by nlinarith : 0 ≤ 2*(1-r^2))
  nlinarith

lemma identical_pair_denominator_bound (r c : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hcr : 0 ≤ c+r) (hc : c ≤ 1) :
    Real.sqrt 2 * Real.sqrt (1-r^2) * (c+r) ≤ 3 * Real.sqrt 6 / 4 := by
  have h0 : 0 ≤ 1-r^2 := by nlinarith
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hsr := Real.sq_sqrt h0
  have hs6 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have hb := identical_pair_denominator_sq_bound r c hr hr1 hcr hc
  have hsq : (Real.sqrt 2 * Real.sqrt (1-r^2) * (c+r))^2 ≤
      (3 * Real.sqrt 6 / 4)^2 := by
    calc
      _ = 2 * (1-r^2) * (c+r)^2 := by rw [mul_pow, mul_pow, hs2, hsr]
      _ ≤ 27/8 := hb
      _ = _ := by nlinarith
  have hnonneg : 0 ≤ 3 * Real.sqrt 6 / 4 := by positivity
  nlinarith

lemma three_line_uniform_constant_gt_one : (1:ℝ) < 32 / (9 * Real.sqrt 6) := by
  have hp : 0 < Real.sqrt (6:ℝ) := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  apply (lt_div_iff₀ (by positivity : 0 < 9 * Real.sqrt (6:ℝ))).2
  nlinarith

lemma identical_pair_uniform_expansion (r c : ℝ)
    (hr : 0 < r) (hrc : r < c) (hc : c ≤ 1) :
    32 / (9 * Real.sqrt 6) ≤
      (r * (c + r ^ 2 / c) + 3*r^4 - 4*r^2 + 3) /
        (Real.sqrt 2 * Real.sqrt (1-r^2) * (c+r)) := by
  have hc0 : 0 < c := lt_trans hr hrc
  have hr1 : r < 1 := lt_of_lt_of_le hrc hc
  have hcr : 0 < c+r := by positivity
  have hd : 0 < Real.sqrt 2 * Real.sqrt (1-r^2) * (c+r) := by
    have : 0 < 1-r^2 := by nlinarith
    positivity
  have hn := identical_pair_numerator_lower r c hr.le hc0
  have hb := identical_pair_denominator_bound r c hr.le hr1.le hcr.le hc
  have hs6 : 0 < Real.sqrt (6:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 32 / (9 * Real.sqrt (6:ℝ)) by positivity)
  apply (le_div_iff₀ hd).2
  have heq : (32 / (9 * Real.sqrt (6:ℝ))) * (3 * Real.sqrt 6 / 4) = 8/3 := by
    field_simp
    ring
  rw [heq] at hh
  exact hh.trans hn

noncomputable def reflectionStep (r : ℝ) : ℝ :=
  r / Real.sqrt (r^2 + 2*(1-r)^2)

lemma reflectionStep_pos (r : ℝ) (hr : 0 < r) : 0 < reflectionStep r := by
  have : 0 < r^2 + 2*(1-r)^2 := by positivity
  exact div_pos hr (Real.sqrt_pos.2 this)

lemma reflectionStep_lt_one (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    reflectionStep r < 1 := by
  have hq : r^2 < r^2 + 2*(1-r)^2 := by nlinarith [sq_pos_of_pos (sub_pos.2 hr1)]
  have hs := (Real.lt_sqrt (by positivity : 0 ≤ r)).2 hq
  exact (div_lt_one (Real.sqrt_pos.2 (by positivity))).2 hs

lemma reflectionStep_lt_self (r : ℝ) (hr : 0 < r) (hthird : r < 1/3) :
    reflectionStep r < r := by
  have hq : 1 < r^2 + 2*(1-r)^2 := by nlinarith
  have hs : 1 < Real.sqrt (r^2 + 2*(1-r)^2) :=
    (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).2 (by simpa using hq)
  exact div_lt_self hr hs

lemma self_lt_reflectionStep (r : ℝ) (hthird : 1/3 < r) (hr1 : r < 1) :
    r < reflectionStep r := by
  have hr : 0 < r := by linarith
  have hq : r^2 + 2*(1-r)^2 < 1 := by nlinarith
  have hs : Real.sqrt (r^2 + 2*(1-r)^2) < 1 :=
    (Real.sqrt_lt (by positivity : 0 ≤ r^2 + 2*(1-r)^2) (by norm_num : (0:ℝ) ≤ 1)).2
      (by simpa using hq)
  unfold reflectionStep
  apply (lt_div_iff₀ (by positivity : 0 < Real.sqrt (r^2 + 2*(1-r)^2))).2
  nlinarith [mul_pos hr (sub_pos.2 hs)]

lemma reflectionStep_third : reflectionStep (1/3) = 1/3 := by
  norm_num [reflectionStep]

def oppositePairRows (x y z t : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; -1, 0; x, y; z, t]

lemma opposite_pair_areGramVectors (x y z t : ℝ)
    (hv : x^2+y^2=1) (hw : z^2+t^2=1) :
    AreGramVectors (oppositePairRows x y z t * (oppositePairRows x y z t)ᵀ)
      (oppositePairRows x y z t) := by
  constructor
  · rfl
  · intro i
    fin_cases i <;> simp [oppositePairRows, Fin.sum_univ_succ, hv, hw]

lemma opposite_pair_scatter (x y z t : ℝ) :
    gramScatter (oppositePairRows x y z t) =
      !![2 + (x^2+z^2)/2 + (x-z)^2/4, x*y+z*t-(x+z)*(y+t)/4;
         x*y+z*t-(x+z)*(y+t)/4, y^2+t^2-(y+t)^2/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gramScatter, oppositePairRows, H, onesMat, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> ring

lemma opposite_pair_scatter_bounds (x y z t : ℝ)
    (hv : x^2+y^2=1) (hw : z^2+t^2=1) :
    2 ≤ gramScatter (oppositePairRows x y z t) 0 0 ∧
    gramScatter (oppositePairRows x y z t) 1 1 ≤ 2 := by
  rw [opposite_pair_scatter]
  constructor <;> norm_num
  · nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg (x-z)]
  · nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg (y+t)]

def identicalPairRows (r c s t : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; 1, 0; -r*c-t*s, -r*s+t*c; -r*c+t*s, -r*s-t*c]

lemma identical_pair_scatter (r c s t : ℝ) :
    gramScatter (identicalPairRows r c s t) =
      !![(1+r*c)^2+2*t^2*s^2, r*s*(1+r*c)-2*t^2*s*c;
         r*s*(1+r*c)-2*t^2*s*c, r^2*s^2+2*t^2*c^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gramScatter, identicalPairRows, H, onesMat, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> ring

lemma identical_pair_scatter_det (r c s t : ℝ) (hcs : c^2+s^2=1) :
    (gramScatter (identicalPairRows r c s t)).det = 2*t^2*(c+r)^2 := by
  rw [identical_pair_scatter]
  simp only [Matrix.det_fin_two]
  change ((1+r*c)^2+2*t^2*s^2) * (r^2*s^2+2*t^2*c^2) -
    (r*s*(1+r*c)-2*t^2*s*c) * (r*s*(1+r*c)-2*t^2*s*c) = _
  calc
    _ = 2*t^2*(c+r*(c^2+s^2))^2 := by ring
    _ = _ := by rw [hcs]; ring

lemma identical_pair_areGramVectors (r c s t : ℝ)
    (hcs : c^2+s^2=1) (hrt : r^2+t^2=1) :
    AreGramVectors (identicalPairRows r c s t * (identicalPairRows r c s t)ᵀ)
      (identicalPairRows r c s t) := by
  constructor
  · rfl
  · intro i
    fin_cases i
    · norm_num [identicalPairRows, Fin.sum_univ_succ]
    · norm_num [identicalPairRows, Fin.sum_univ_succ]
    · have heq : (-r*c-t*s)^2+(-r*s+t*c)^2=1 := by
        calc
          _ = (r^2+t^2)*(c^2+s^2) := by ring
          _ = 1 := by rw [hcs, hrt]; norm_num
      simpa [identicalPairRows, Fin.sum_univ_succ] using heq
    · have heq : (-r*c+t*s)^2+(-r*s-t*c)^2=1 := by
        calc
          _ = (r^2+t^2)*(c^2+s^2) := by ring
          _ = 1 := by rw [hcs, hrt]; norm_num
      simpa [identicalPairRows, Fin.sum_univ_succ] using heq

lemma rownorm_cotangent {m : ℕ} (X : Matrix (Fin m) (Fin 2) ℝ) (i : Fin m)
    (hx : 0 < ∑ k, X i k ^ 2) :
    rownorm X i 0 / rownorm X i 1 = X i 0 / X i 1 := by
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.2 hx).ne' _ _

lemma identical_pair_midpoint_expansion_identity (r c s : ℝ)
    (hcs : c^2+s^2=1) (hc : c ≠ 0) (hcr : c^2-r^2 ≠ 0) :
    ((1+r*c)^2+2*(1-r^2)*s^2) * (-s*c/(c^2-r^2)) +
      (r*s*(1+r*c)-2*(1-r^2)*s*c) =
    (-s*c/(c^2-r^2)) *
      (r*(c+r^2/c)+3*r^4-4*r^2+3) := by
  field_simp [hc, hcr]
  linear_combination 2*c*s*(r^2-1)*hcs

lemma identical_pair_midpoint_expansion (r c s : ℝ)
    (hcs : c^2+s^2=1) (hr : 0 < r) (hrc : r < c) (hc : c ≤ 1)
    (hs : s ≠ 0) :
    ((((1+r*c)^2+2*(1-r^2)*s^2) * (-s*c/(c^2-r^2)) +
      (r*s*(1+r*c)-2*(1-r^2)*s*c)) /
        (Real.sqrt 2 * Real.sqrt (1-r^2) * (c+r))) /
      (-s*c/(c^2-r^2)) =
    (r*(c+r^2/c)+3*r^4-4*r^2+3) /
        (Real.sqrt 2 * Real.sqrt (1-r^2) * (c+r)) := by
  have hc0 : 0 < c := lt_trans hr hrc
  have hcr0 : c^2-r^2 ≠ 0 := by nlinarith
  rw [identical_pair_midpoint_expansion_identity r c s hcs hc0.ne' hcr0]
  have hm : -s*c/(c^2-r^2) ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) hc0.ne') hcr0
  field_simp

lemma reflection_radicand_pos (r : ℝ) : 0 < r^2+2*(1-r)^2 := by
  nlinarith [sq_nonneg (3*r-2)]

lemma continuous_reflectionStep : Continuous reflectionStep := by
  unfold reflectionStep
  exact continuous_id.div (by fun_prop)
    (fun r => (Real.sqrt_pos.2 (reflection_radicand_pos r)).ne')

lemma reflectionStep_fixed_iff (r : ℝ) :
    reflectionStep r = r ↔ r=0 ∨ r=1/3 ∨ r=1 := by
  constructor
  · intro hf
    by_cases hr : r=0
    · exact Or.inl hr
    · right
      have hq := reflection_radicand_pos r
      have heq : r = r * Real.sqrt (r^2+2*(1-r)^2) :=
        (div_eq_iff (Real.sqrt_pos.2 hq).ne').1 hf
      have hs : Real.sqrt (r^2+2*(1-r)^2)=1 :=
        mul_left_cancel₀ hr (by nlinarith : r*Real.sqrt (r^2+2*(1-r)^2)=r*1)
      have hsq := Real.sq_sqrt hq.le
      rw [hs] at hsq
      have hp : (3*r-1)*(r-1)=0 := by nlinarith
      rcases mul_eq_zero.mp hp with h | h
      · left; linarith
      · right; linarith
  · rintro (rfl | rfl | rfl) <;> norm_num [reflectionStep]

lemma reflection_sequence_limit_is_fixed (r : ℕ → ℝ) (L : ℝ)
    (hnext : ∀ n, r (n+1)=reflectionStep (r n))
    (hlim : Tendsto r atTop (nhds L)) : reflectionStep L=L := by
  have hshift : Tendsto (fun n => r (n+1)) atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat 1).2 hlim
  have hrec : Tendsto (fun n => reflectionStep (r n)) atTop (nhds L) := by
    simpa only [hnext] using hshift
  exact tendsto_nhds_unique (continuous_reflectionStep.continuousAt.tendsto.comp hlim) hrec

lemma reflection_sequence_tendsto_zero (r : ℕ → ℝ)
    (hnext : ∀ n, r (n+1)=reflectionStep (r n))
    (hr0 : 0 < r 0) (hthird : r 0 < 1/3) : Tendsto r atTop (nhds 0) := by
  have hb : ∀ n, 0 < r n ∧ r n ≤ r 0 := by
    intro n
    induction n with
    | zero => exact ⟨hr0, le_rfl⟩
    | succ n ih =>
      rw [hnext]
      exact ⟨reflectionStep_pos _ ih.1,
        (reflectionStep_lt_self _ ih.1 (lt_of_le_of_lt ih.2 hthird)).le.trans ih.2⟩
  have hanti : Antitone r := antitone_nat_of_succ_le (fun n => by
    rw [hnext]
    exact (reflectionStep_lt_self _ (hb n).1 (lt_of_le_of_lt (hb n).2 hthird)).le)
  have hbdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hb n).1.le⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hfix := (reflectionStep_fixed_iff _).1 (reflection_sequence_limit_is_fixed r _ hnext hlim)
  have hupper : (⨅ n, r n) ≤ r 0 := ciInf_le hbdd 0
  rcases hfix with h | h | h
  · simpa only [h] using hlim
  · rw [h] at hupper; linarith
  · rw [h] at hupper; linarith

lemma reflection_sequence_tendsto_one (r : ℕ → ℝ)
    (hnext : ∀ n, r (n+1)=reflectionStep (r n))
    (hthird : 1/3 < r 0) (hr1 : r 0 < 1) : Tendsto r atTop (nhds 1) := by
  have hb : ∀ n, r 0 ≤ r n ∧ r n < 1 := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hr1⟩
    | succ n ih =>
      rw [hnext]
      have hthirdn := lt_of_lt_of_le hthird ih.1
      exact ⟨ih.1.trans (self_lt_reflectionStep _ hthirdn ih.2).le,
        reflectionStep_lt_one _ (by linarith) ih.2⟩
  have hmono : Monotone r := monotone_nat_of_le_succ (fun n => by
    rw [hnext]
    exact (self_lt_reflectionStep _ (lt_of_lt_of_le hthird (hb n).1) (hb n).2).le)
  have hbdd : BddAbove (Set.range r) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hb n).2.le⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hfix := (reflectionStep_fixed_iff _).1 (reflection_sequence_limit_is_fixed r _ hnext hlim)
  have hlower : r 0 ≤ (⨆ n, r n) := le_ciSup hbdd 0
  rcases hfix with h | h | h
  · rw [h] at hlower; linarith
  · rw [h] at hlower; linarith
  · simpa only [h] using hlim

lemma reflection_sequence_third (r : ℕ → ℝ)
    (hnext : ∀ n, r (n+1)=reflectionStep (r n)) (hthird : r 0=1/3) :
    ∀ n, r n=1/3 := by
  intro n
  induction n with
  | zero => exact hthird
  | succ n ih => rw [hnext, ih, reflectionStep_third]

def reflectionGram (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, -r, -r; 1, 1, -r, -r;
     -r, -r, 1, 2*r^2-1; -r, -r, 2*r^2-1, 1]

lemma reflection_gram (r t : ℝ) (hrt : r^2+t^2=1) :
    identicalPairRows r 1 0 t * (identicalPairRows r 1 0 t)ᵀ = reflectionGram r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [identicalPairRows, reflectionGram, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    nlinarith [hrt]

lemma reflection_core (r : ℝ) :
    reflectionGram r * H 4 * reflectionGram r =
      (1+r)^2 •
        !![1, 1, -r, -r; 1, 1, -r, -r;
           -r, -r, r^2+2*(1-r)^2, r^2-2*(1-r)^2;
           -r, -r, r^2-2*(1-r)^2, r^2+2*(1-r)^2] := by
  have hH : H 4 = (!![(3/4:ℝ), -1/4, -1/4, -1/4;
      -1/4, 3/4, -1/4, -1/4; -1/4, -1/4, 3/4, -1/4;
      -1/4, -1/4, -1/4, 3/4]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H, onesMat, Matrix.one_apply]
  rw [hH]
  ext i j
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [reflectionGram, Fin.sum_univ_succ] <;> ring

lemma reflection_rowLen (r : ℝ) (hr : 0 ≤ r) :
    rowLen (reflectionGram r) =
      ![1+r, 1+r, (1+r)*Real.sqrt (r^2+2*(1-r)^2),
        (1+r)*Real.sqrt (r^2+2*(1-r)^2)] := by
  have h1 : 0 ≤ 1+r := by positivity
  have hs : Real.sqrt ((1+r)^2) = 1+r := Real.sqrt_sq h1
  have hsq : Real.sqrt ((1+r)^2*(r^2+2*(1-r)^2)) =
      (1+r)*Real.sqrt (r^2+2*(1-r)^2) := by
    rw [Real.sqrt_mul (sq_nonneg _), hs]
  funext i
  fin_cases i <;>
    simp [rowLen, rowLenSq, reflection_core, hs, hsq]

lemma reflection_pearson (r : ℝ) (hr : 0 ≤ r) :
    pearson (reflectionGram r) = reflectionGram (reflectionStep r) := by
  have h1 : 1+r ≠ 0 := by positivity
  have hq := reflection_radicand_pos r
  have hsq := Real.sq_sqrt hq.le
  have hs : Real.sqrt (r^2+2*(1-r)^2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  unfold pearson
  rw [reflection_core, reflection_rowLen r hr]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, reflectionGram, reflectionStep] <;>
    field_simp [h1, hs] <;> nlinarith [hsq]

lemma continuous_reflectionGram : Continuous reflectionGram := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [reflectionGram] <;> fun_prop

lemma reflection_gram_sequence_tendsto_zero (r : ℕ → ℝ)
    (hnext : ∀ n, r (n+1)=reflectionStep (r n))
    (hr0 : 0 < r 0) (hthird : r 0 < 1/3) :
    Tendsto (fun n => reflectionGram (r n)) atTop (nhds (reflectionGram 0)) := by
  exact continuous_reflectionGram.continuousAt.tendsto.comp
    (reflection_sequence_tendsto_zero r hnext hr0 hthird)

lemma reflection_gram_sequence_tendsto_one (r : ℕ → ℝ)
    (hnext : ∀ n, r (n+1)=reflectionStep (r n))
    (hthird : 1/3 < r 0) (hr1 : r 0 < 1) :
    Tendsto (fun n => reflectionGram (r n)) atTop (nhds (reflectionGram 1)) := by
  exact continuous_reflectionGram.continuousAt.tendsto.comp
    (reflection_sequence_tendsto_one r hnext hthird hr1)

lemma reflection_orbit_coordinates
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hnext : ∀ n, R (n+1)=pearson (R n)) (hinit : R 0=reflectionGram r₀) :
    ∃ r : ℕ → ℝ, r 0=r₀ ∧ (∀ n, r (n+1)=reflectionStep (r n)) ∧
      (∀ n, 0 < r n) ∧ ∀ n, R n=reflectionGram (r n) := by
  let r : ℕ → ℝ := fun n => (reflectionStep^[n]) r₀
  have hrinit : r 0=r₀ := rfl
  have hrnext : ∀ n, r (n+1)=reflectionStep (r n) := by
    intro n
    exact Function.iterate_succ_apply' _ _ _
  have hrpos : ∀ n, 0 < r n := by
    intro n
    induction n with
    | zero => exact hr₀
    | succ n ih => rw [hrnext]; exact reflectionStep_pos _ ih
  refine ⟨r, hrinit, hrnext, hrpos, ?_⟩
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih => rw [hnext, ih, reflection_pearson _ (hrpos n).le, hrnext]

lemma reflection_orbit_converges
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ < 1)
    (hnext : ∀ n, R (n+1)=pearson (R n)) (hinit : R 0=reflectionGram r₀) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  obtain ⟨r, hrinit, hrnext, hrpos, hrepr⟩ :=
    reflection_orbit_coordinates R r₀ hr₀ hnext hinit
  have hR : R = fun n => reflectionGram (r n) := funext hrepr
  rcases lt_trichotomy r₀ (1/3) with hl | he | hg
  · refine ⟨reflectionGram 0, ?_⟩
    rw [hR]
    exact reflection_gram_sequence_tendsto_zero r hrnext (hrpos 0) (by rwa [hrinit])
  · have hc := reflection_sequence_third r hrnext (hrinit.trans he)
    refine ⟨reflectionGram (1/3), ?_⟩
    simp only [hR, hc]
    exact tendsto_const_nhds
  · refine ⟨reflectionGram 1, ?_⟩
    rw [hR]
    exact reflection_gram_sequence_tendsto_one r hrnext (by rwa [hrinit]) (by rwa [hrinit])

lemma triangular_cotangent_update {m : ℕ} (X : Matrix (Fin m) (Fin 2) ℝ)
    (i : Fin m) (a b d : ℝ) (hd : 0 < d) (hy : X i 1 ≠ 0) :
    let Y := rownorm (X * !![a, 0; b, Real.sqrt d])
    Y i 0 / Y i 1 = (a*(X i 0 / X i 1)+b) / Real.sqrt d := by
  dsimp only
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hrow : 0 < ∑ k, (X * !![a, 0; b, Real.sqrt d]) i k ^ 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_succ]
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero hy hs), sq_nonneg (X i 0*a+X i 1*b)]
  rw [rownorm_cotangent _ _ hrow]
  simp [Matrix.mul_apply, Fin.sum_univ_succ]
  field_simp

lemma cotangent_difference_update (q p a b d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    |(a*q+b)/Real.sqrt d - (a*p+b)/Real.sqrt d| =
      (a/Real.sqrt d) * |q-p| := by
  have heq : (a*q+b)/Real.sqrt d - (a*p+b)/Real.sqrt d =
      (a/Real.sqrt d)*(q-p) := by ring
  rw [heq, abs_mul, abs_of_nonneg (div_nonneg ha (Real.sqrt_nonneg _))]

lemma opposite_pair_cotangent_nondecrease {m : ℕ}
    (X : Matrix (Fin m) (Fin 2) ℝ) (i j : Fin m) (a b C : ℝ)
    (ha : 2 ≤ a) (hC : C ≤ 2) (hdet : 0 < a*C-b^2)
    (hi : X i 1 ≠ 0) (hj : X j 1 ≠ 0) :
    let Y := rownorm (X * !![a, 0; b, Real.sqrt (a*C-b^2)])
    |X i 0 / X i 1 - X j 0 / X j 1| ≤ |Y i 0 / Y i 1 - Y j 0 / Y j 1| := by
  dsimp only
  rw [triangular_cotangent_update X i a b (a*C-b^2) hdet hi,
      triangular_cotangent_update X j a b (a*C-b^2) hdet hj,
      cotangent_difference_update _ _ _ _ _ (by linarith) hdet]
  have hm := opposite_pair_multiplier_ge_one a b C ha hC hdet
  nlinarith [abs_nonneg (X i 0 / X i 1 - X j 0 / X j 1)]

lemma opposite_pair_multiplier_sq_lower (a b C : ℝ)
    (ha : 0 ≤ a) (hC : C ≤ 2) (hdet : 0 < a*C-b^2) :
    a/2 ≤ (a/Real.sqrt (a*C-b^2))^2 := by
  rw [div_pow, Real.sq_sqrt hdet.le]
  apply (le_div_iff₀ hdet).2
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 hC),
    mul_nonneg ha (sq_nonneg b)]


namespace FourLines

lemma centering_estimate (k l U V beta : ℝ)
    (hU : 0 ≤ U) (_hV : 0 ≤ V) (hUV : 0 < U + V)
    (hUsq : U ^ 2 = (1 - k) * (1 - l))
    (hVsq : V ^ 2 = (1 + k) * (1 + l))
    (hlo : U ≤ beta) (hhi : beta ≤ 2 * U / (U + V)) :
    k ^ 2 + l ^ 2 ≤ 3 / 2 * (k ^ 2 + l ^ 2) +
      1 / 2 * (k + l) * (1 - beta) := by
  by_cases hs : 0 ≤ k + l
  · have hUVle : U ≤ V := by nlinarith [sq_nonneg (U - V)]
    have hb : beta ≤ 1 := by
      have := (le_div_iff₀ hUV).mp hhi
      nlinarith
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hb), sq_nonneg k, sq_nonneg l]
  · by_cases hb : 1 ≤ beta
    · have hm := mul_nonneg (neg_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hb)
      nlinarith [sq_nonneg k, sq_nonneg l]
    · have hb' : beta < 1 := lt_of_not_ge hb
      have hU1 : U < 1 := lt_of_le_of_lt hlo hb'
      have hU2 : U ^ 2 ≤ U := by nlinarith [mul_nonneg hU (sub_nonneg.mpr hU1.le)]
      have hkl : k * l < 0 := by nlinarith
      have hs1 : -1 ≤ k + l := by nlinarith [sq_nonneg V]
      have hsmall : 1 - beta ≤ -(k * l) := by nlinarith
      have hm := mul_nonneg (show 0 ≤ k + l + 1 by linarith)
        (show 0 ≤ 1 - beta by linarith)
      nlinarith [sq_nonneg (k + l)]

noncomputable def radialSkew (z r : ℝ) : ℝ :=
  (1 + z ^ 2 - r ^ 2) / Real.sqrt ((1 + z ^ 2 - r ^ 2) ^ 2 + 4 * r ^ 2)

lemma radialSkew_square_lower (z r : ℝ) :
    ((1 + z ^ 2 - r ^ 2) / (1 + z ^ 2 + r ^ 2)) ^ 2 ≤
      radialSkew z r ^ 2 := by
  have hden : 0 < (1 + z ^ 2 - r ^ 2) ^ 2 + 4 * r ^ 2 := by
    nlinarith [sq_nonneg (1 + z ^ 2 - r ^ 2), sq_nonneg z, sq_nonneg r]
  have hsum : 0 < 1 + z ^ 2 + r ^ 2 := by positivity
  rw [radialSkew, div_pow, div_pow, Real.sq_sqrt hden.le]
  apply div_le_div_of_nonneg_left (sq_nonneg _) hden
  nlinarith [mul_nonneg (sq_nonneg z) (sq_nonneg r)]

lemma radialSkew_gap (p z d : ℝ) (hp : 1 < p) :
    ((p - 1) / (p + 1)) ^ 2 ≤ radialSkew z (p * d) ^ 2 + radialSkew z d ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p + 1 := by linarith
  have hd0 : 0 ≤ d ^ 2 := sq_nonneg d
  have hz0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hdelta : 0 ≤ (p - 1) / (p + 1) := by positivity
  by_cases hcase : p * d ^ 2 ≤ 1 + z ^ 2
  · have hden : 0 < 1 + z ^ 2 + d ^ 2 := by positivity
    have hr : (p - 1) / (p + 1) ≤
        (1 + z ^ 2 - d ^ 2) / (1 + z ^ 2 + d ^ 2) := by
      apply (div_le_div_iff₀ hp1 hden).mpr
      nlinarith
    have hr0 : 0 ≤ (1 + z ^ 2 - d ^ 2) / (1 + z ^ 2 + d ^ 2) := hdelta.trans hr
    have hs := (sq_le_sq₀ hdelta hr0).mpr hr
    have hb := radialSkew_square_lower z d
    nlinarith [sq_nonneg (radialSkew z (p * d))]
  · have hbig : p * (1 + z ^ 2) ≤ (p * d) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (le_of_not_ge hcase) hp0.le
      nlinarith
    have hden : 0 < 1 + z ^ 2 + (p * d) ^ 2 := by positivity
    have hr : (p - 1) / (p + 1) ≤
        -((1 + z ^ 2 - (p * d) ^ 2) / (1 + z ^ 2 + (p * d) ^ 2)) := by
      rw [← neg_div]
      apply (div_le_div_iff₀ hp1 hden).mpr
      nlinarith
    have hr0 := hdelta.trans hr
    have hs := (sq_le_sq₀ hdelta hr0).mpr hr
    rw [neg_sq] at hs
    have hb := radialSkew_square_lower z (p * d)
    nlinarith [sq_nonneg (radialSkew z d)]

lemma skew_growth (a b c z D gap : ℝ) (hz : 0 < z) (hD : 0 < D)
    (hD2 : D ≤ 2) (htrace : 2 * D ≤ a + c) (hgap0 : 0 ≤ gap)
    (hgap : gap ≤ a - c + 2 * b / z) :
    1 + gap / 4 ≤ ((a * z + b) / D) / z := by
  rw [mul_div_assoc] at hgap
  have hnum : D * (1 + gap / 4) ≤ a + b / z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD2) hgap0]
  have heq : ((a * z + b) / D) / z = (a + b / z) / D := by
    field_simp
  rw [heq]
  exact (le_div_iff₀ hD).mpr (by nlinarith only [hnum])

lemma fourline_skew_growth (p d a b c z D U V beta : ℝ)
    (hp : 1 < p) (hz : 0 < z) (hD : 0 < D) (hD2 : D ≤ 2)
    (htrace : 2 * D ≤ a + c)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hUV : 0 < U + V)
    (hUsq : U ^ 2 = (1 - radialSkew z (p * d)) * (1 - radialSkew z d))
    (hVsq : V ^ 2 = (1 + radialSkew z (p * d)) * (1 + radialSkew z d))
    (hlo : U ≤ beta) (hhi : beta ≤ 2 * U / (U + V))
    (hid : a - c + 2 * b / z =
      3 / 2 * (radialSkew z (p * d) ^ 2 + radialSkew z d ^ 2) +
      1 / 2 * (radialSkew z (p * d) + radialSkew z d) * (1 - beta)) :
    1 + 1 / 4 * ((p - 1) / (p + 1)) ^ 2 ≤ ((a * z + b) / D) / z := by
  have hcenter := centering_estimate _ _ U V beta hU hV hUV hUsq hVsq hlo hhi
  have hgap := radialSkew_gap p z d hp
  have h := skew_growth a b c z D (((p - 1) / (p + 1)) ^ 2)
    hz hD hD2 htrace (sq_nonneg _) (by linarith)
  linarith only [h]

noncomputable def metric (z d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![d, z; z, (1 + z ^ 2) / d]

noncomputable def normalizedMetric (z d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (metric z d).trace⁻¹ • metric z d

lemma metric_det (z d : ℝ) (hd : d ≠ 0) : (metric z d).det = 1 := by
  simp only [metric, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

lemma normalizedMetric_det_bound (z d : ℝ) (hd : 0 < d) :
    0 ≤ (normalizedMetric z d).det ∧
    (normalizedMetric z d).det ≤ 1 / (4 * (1 + z ^ 2)) := by
  have heq : d * ((1 + z ^ 2) / d) = 1 + z ^ 2 := by field_simp
  have htrace : (metric z d).trace = d + (1 + z ^ 2) / d := by
    simp [metric, Matrix.trace, Fin.sum_univ_two]
  have hpos : 0 < (metric z d).trace := by rw [htrace]; positivity
  have hbound : 4 * (1 + z ^ 2) ≤ (metric z d).trace ^ 2 := by
    rw [htrace]
    nlinarith [sq_nonneg (d - (1 + z ^ 2) / d)]
  have hdet : (normalizedMetric z d).det = 1 / (metric z d).trace ^ 2 := by
    simp [normalizedMetric, metric_det z d hd.ne', inv_pow]
  rw [hdet]
  constructor
  · positivity
  · apply one_div_le_one_div_of_le (by positivity) hbound

lemma skew_tendsto_atTop (p : ℝ) (z : ℕ → ℝ) (hp : 1 < p) (hz : 0 < z 0)
    (hstep : ∀ n, (1 + 1 / 4 * ((p - 1) / (p + 1)) ^ 2) * z n ≤ z (n + 1)) :
    Tendsto z atTop atTop := by
  apply tendsto_atTop_of_geom_le hz _ hstep
  have : 0 < ((p - 1) / (p + 1)) ^ 2 := by positivity
  linarith

lemma normalizedMetric_det_tendsto_zero (z d : ℕ → ℝ)
    (hd : ∀ n, 0 < d n) (hz : Tendsto z atTop atTop) :
    Tendsto (fun n => (normalizedMetric (z n) (d n)).det) atTop (nhds 0) := by
  have hsq : Tendsto (fun n => z n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hz
  have hden : Tendsto (fun n => 4 * (1 + z n ^ 2)) atTop atTop :=
    (tendsto_atTop_mono (fun n => by linarith : ∀ n, z n ^ 2 ≤ 1 + z n ^ 2) hsq).const_mul_atTop (by norm_num)
  have hinv : Tendsto (fun n => 1 / (4 * (1 + z n ^ 2))) atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  exact squeeze_zero (fun n => (normalizedMetric_det_bound _ _ (hd n)).1)
    (fun n => (normalizedMetric_det_bound _ _ (hd n)).2) hinv

noncomputable def circleRow (q : ℝ) : Fin 2 → ℝ :=
  ![q / Real.sqrt (1 + q ^ 2), 1 / Real.sqrt (1 + q ^ 2)]

noncomputable def skewMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1 / z; 1 / z, -1]

noncomputable def skewForm (z : ℝ) (v w : Fin 2 → ℝ) : ℝ :=
  v 0 * w 0 + (v 0 * w 1 + v 1 * w 0) / z - v 1 * w 1

lemma skewForm_eq_matrix (z : ℝ) (v w : Fin 2 → ℝ) :
    skewForm z v w = v ⬝ᵥ (skewMatrix z *ᵥ w) := by
  simp [skewForm, skewMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

lemma circleRow_unit (q : ℝ) : ∑ i, circleRow q i ^ 2 = 1 := by
  have hs : 0 < 1 + q ^ 2 := by positivity
  simp only [circleRow, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, div_pow, one_pow, Real.sq_sqrt hs.le]
  field_simp
  ring

lemma pair_sqrt (z r : ℝ) :
    Real.sqrt (1 + (z + r) ^ 2) * Real.sqrt (1 + (z - r) ^ 2) =
      Real.sqrt ((1 + z ^ 2 - r ^ 2) ^ 2 + 4 * r ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

lemma circleRow_pair_dot (z r : ℝ) :
    circleRow (z + r) ⬝ᵥ circleRow (z - r) = radialSkew z r := by
  have heq : circleRow (z + r) ⬝ᵥ circleRow (z - r) =
      (1 + z ^ 2 - r ^ 2) /
        (Real.sqrt (1 + (z + r) ^ 2) * Real.sqrt (1 + (z - r) ^ 2)) := by
    simp [circleRow, dotProduct, Fin.sum_univ_two]
    ring
  rw [heq, pair_sqrt, radialSkew]

lemma skewForm_circleRow_self (z q : ℝ) :
    skewForm z (circleRow q) (circleRow q) =
      (q ^ 2 + 2 * q / z - 1) / (1 + q ^ 2) := by
  have hs : 0 ≤ 1 + q ^ 2 := by positivity
  have heq : skewForm z (circleRow q) (circleRow q) =
      (q ^ 2 + 2 * q / z - 1) / (Real.sqrt (1 + q ^ 2)) ^ 2 := by
    simp [skewForm, circleRow]
    ring
  rw [heq, Real.sq_sqrt hs]

lemma skewForm_circleRow_pair (z r : ℝ) (hz : z ≠ 0) :
    skewForm z (circleRow (z + r)) (circleRow (z - r)) = radialSkew z r := by
  have heq : skewForm z (circleRow (z + r)) (circleRow (z - r)) =
      ((z + r) * (z - r) + ((z + r) + (z - r)) / z - 1) /
        (Real.sqrt (1 + (z + r) ^ 2) * Real.sqrt (1 + (z - r) ^ 2)) := by
    simp [skewForm, circleRow]
    ring
  have hnum : (z + r) * (z - r) + ((z + r) + (z - r)) / z - 1 =
      1 + z ^ 2 - r ^ 2 := by field_simp; ring
  rw [heq, hnum, pair_sqrt, radialSkew]

lemma skewForm_circleRow_pair_sum (z r : ℝ) (hz : z ≠ 0) :
    skewForm z (circleRow (z + r)) (circleRow (z + r)) +
      skewForm z (circleRow (z - r)) (circleRow (z - r)) =
        2 * radialSkew z r ^ 2 := by
  have hplus : 0 < 1 + (z + r) ^ 2 := by positivity
  have hminus : 0 < 1 + (z - r) ^ 2 := by positivity
  have hden : 0 < (1 + z ^ 2 - r ^ 2) ^ 2 + 4 * r ^ 2 := by
    nlinarith [sq_nonneg (1 + z ^ 2 - r ^ 2), sq_nonneg z, sq_nonneg r]
  rw [skewForm_circleRow_self, skewForm_circleRow_self, radialSkew, div_pow,
    Real.sq_sqrt hden.le]
  have hfactor : (1 + z ^ 2 - r ^ 2) ^ 2 + 4 * r ^ 2 =
      (1 + (z + r) ^ 2) * (1 + (z - r) ^ 2) := by ring
  rw [hfactor]
  field_simp [hz, hplus.ne', hminus.ne']
  ring

lemma skewForm_pair_difference (z r : ℝ) (hz : z ≠ 0) :
    skewForm z (circleRow (z + r) - circleRow (z - r))
      (circleRow (z + r) - circleRow (z - r)) =
        -2 * radialSkew z r * (1 - radialSkew z r) := by
  have heq : skewForm z (circleRow (z + r) - circleRow (z - r))
      (circleRow (z + r) - circleRow (z - r)) =
      skewForm z (circleRow (z + r)) (circleRow (z + r)) +
      skewForm z (circleRow (z - r)) (circleRow (z - r)) -
      2 * skewForm z (circleRow (z + r)) (circleRow (z - r)) := by
    simp [skewForm]
    ring
  rw [heq, skewForm_circleRow_pair_sum z r hz, skewForm_circleRow_pair z r hz]
  ring

lemma skewForm_neg_neg (z : ℝ) (v w : Fin 2 → ℝ) :
    skewForm z (-v) (-w) = skewForm z v w := by
  simp [skewForm]

lemma skewForm_sub_self (z : ℝ) (v w : Fin 2 → ℝ) :
    skewForm z (v - w) (v - w) =
      skewForm z v v + skewForm z w w - 2 * skewForm z v w := by
  simp [skewForm]
  ring

lemma skew_scatter_trace (z : ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ) :
    (skewMatrix z * FixedPoints.GC4.gramScatter Y).trace =
      (∑ i, skewForm z (Y i) (Y i)) -
        1 / 4 * skewForm z (∑ i, Y i) (∑ i, Y i) := by
  have hsum : (∑ i, Y i) = Y 0 + Y 1 + Y 2 + Y 3 := Fin.sum_univ_four Y
  rw [hsum]
  simp [Matrix.trace, Matrix.mul_apply, FixedPoints.GC4.gramScatter,
    FixedPoints.H, FixedPoints.onesMat, Fin.sum_univ_four, Fin.sum_univ_two,
    skewMatrix, skewForm, Matrix.vecMul, dotProduct]
  ring

noncomputable def fourRows (z p d : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  ![circleRow (z + p * d), -circleRow (z - p * d),
    circleRow (z - d), -circleRow (z + d)]

lemma fourRows_unit (z p d : ℝ) (i : Fin 4) :
    ∑ j, fourRows z p d i j ^ 2 = 1 := by
  fin_cases i
  · simpa [fourRows] using circleRow_unit (z + p * d)
  · simpa [fourRows] using circleRow_unit (z - p * d)
  · simpa [fourRows] using circleRow_unit (z - d)
  · simpa [fourRows] using circleRow_unit (z + d)

lemma fourRows_center_identity (z p d beta : ℝ) (hz : z ≠ 0)
    (hcross : skewForm z
      (circleRow (z + p * d) - circleRow (z - p * d))
      (circleRow (z + d) - circleRow (z - d)) =
        -beta * (radialSkew z (p * d) + radialSkew z d)) :
    (skewMatrix z * FixedPoints.GC4.gramScatter (fourRows z p d)).trace =
      3 / 2 * (radialSkew z (p * d) ^ 2 + radialSkew z d ^ 2) +
      1 / 2 * (radialSkew z (p * d) + radialSkew z d) * (1 - beta) := by
  rw [skew_scatter_trace]
  have hsum : ∑ i, fourRows z p d i =
      (circleRow (z + p * d) - circleRow (z - p * d)) -
      (circleRow (z + d) - circleRow (z - d)) := by
    ext j
    simp [fourRows, Fin.sum_univ_four]
    ring
  have hquad : ∑ i, skewForm z (fourRows z p d i) (fourRows z p d i) =
      2 * radialSkew z (p * d) ^ 2 + 2 * radialSkew z d ^ 2 := by
    simp only [Fin.sum_univ_four, fourRows, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val,
      skewForm_neg_neg]
    have hp := skewForm_circleRow_pair_sum z (p * d) hz
    have hd := skewForm_circleRow_pair_sum z d hz
    linarith
  rw [hsum, hquad, skewForm_sub_self, skewForm_pair_difference z (p * d) hz,
    skewForm_pair_difference z d hz, hcross]
  ring

lemma gramScatter_entry (Y : Matrix (Fin 4) (Fin 2) ℝ) (i j : Fin 2) :
    FixedPoints.GC4.gramScatter Y i j =
      (∑ k, Y k i * Y k j) - (∑ k, Y k i) * (∑ k, Y k j) / 4 := by
  simp [FixedPoints.GC4.gramScatter, Matrix.mul_apply, FixedPoints.H,
    FixedPoints.onesMat, Fin.sum_univ_four]
  ring

lemma gramScatter_symmetric (Y : Matrix (Fin 4) (Fin 2) ℝ) (i j : Fin 2) :
    FixedPoints.GC4.gramScatter Y i j = FixedPoints.GC4.gramScatter Y j i := by
  rw [gramScatter_entry, gramScatter_entry]
  simp only [mul_comm]

lemma gramScatter_diagonal_nonneg (Y : Matrix (Fin 4) (Fin 2) ℝ) (i : Fin 2) :
    0 ≤ FixedPoints.GC4.gramScatter Y i i := by
  rw [gramScatter_entry]
  simp only [Fin.sum_univ_four]
  nlinarith [sq_nonneg (Y 0 i - Y 1 i), sq_nonneg (Y 0 i - Y 2 i),
    sq_nonneg (Y 0 i - Y 3 i), sq_nonneg (Y 1 i - Y 2 i),
    sq_nonneg (Y 1 i - Y 3 i), sq_nonneg (Y 2 i - Y 3 i)]

lemma gramScatter_trace_le_four (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hunit : ∀ i, ∑ j, Y i j ^ 2 = 1) :
    (FixedPoints.GC4.gramScatter Y).trace ≤ 4 := by
  have hu0 := hunit 0
  have hu1 := hunit 1
  have hu2 := hunit 2
  have hu3 := hunit 3
  simp only [Fin.sum_univ_two] at hu0 hu1 hu2 hu3
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, gramScatter_entry, Fin.sum_univ_four]
  nlinarith [sq_nonneg (Y 0 0 + Y 1 0 + Y 2 0 + Y 3 0),
    sq_nonneg (Y 0 1 + Y 1 1 + Y 2 1 + Y 3 1)]

lemma gramScatter_sqrt_det_bounds (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hunit : ∀ i, ∑ j, Y i j ^ 2 = 1)
    (hdet : 0 < (FixedPoints.GC4.gramScatter Y).det) :
    0 < Real.sqrt (FixedPoints.GC4.gramScatter Y).det ∧
    Real.sqrt (FixedPoints.GC4.gramScatter Y).det ≤ 2 ∧
    2 * Real.sqrt (FixedPoints.GC4.gramScatter Y).det ≤
      FixedPoints.GC4.gramScatter Y 0 0 + FixedPoints.GC4.gramScatter Y 1 1 := by
  have hs := Real.sq_sqrt hdet.le
  have hp := Real.sqrt_pos.mpr hdet
  have hdiag0 := gramScatter_diagonal_nonneg Y 0
  have hdiag1 := gramScatter_diagonal_nonneg Y 1
  have hsym := gramScatter_symmetric Y 0 1
  have htrace := gramScatter_trace_le_four Y hunit
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htrace
  have hb : 2 * Real.sqrt (FixedPoints.GC4.gramScatter Y).det ≤
      FixedPoints.GC4.gramScatter Y 0 0 + FixedPoints.GC4.gramScatter Y 1 1 := by
    have heq : (FixedPoints.GC4.gramScatter Y).det =
        FixedPoints.GC4.gramScatter Y 0 0 * FixedPoints.GC4.gramScatter Y 1 1 -
          FixedPoints.GC4.gramScatter Y 0 1 ^ 2 := by
      rw [Matrix.det_fin_two, ← hsym]
      ring
    nlinarith [sq_nonneg (FixedPoints.GC4.gramScatter Y 0 0 -
      FixedPoints.GC4.gramScatter Y 1 1), sq_nonneg (FixedPoints.GC4.gramScatter Y 0 1)]
  exact ⟨hp, by linarith, hb⟩

lemma skew_scatter_trace_entries (z : ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ) :
    (skewMatrix z * FixedPoints.GC4.gramScatter Y).trace =
      FixedPoints.GC4.gramScatter Y 0 0 - FixedPoints.GC4.gramScatter Y 1 1 +
      2 * FixedPoints.GC4.gramScatter Y 0 1 / z := by
  simp only [Matrix.trace, Fin.sum_univ_two]
  simp [skewMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [← gramScatter_symmetric Y 0 1]
  ring

def CenteringCertificate (z p d : ℝ) : Prop :=
  ∃ U V beta : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ 0 < U + V ∧
    U ^ 2 = (1 - radialSkew z (p * d)) * (1 - radialSkew z d) ∧
    V ^ 2 = (1 + radialSkew z (p * d)) * (1 + radialSkew z d) ∧
    U ≤ beta ∧ beta ≤ 2 * U / (U + V) ∧
    skewForm z (circleRow (z + p * d) - circleRow (z - p * d))
      (circleRow (z + d) - circleRow (z - d)) =
        -beta * (radialSkew z (p * d) + radialSkew z d)

lemma fourRows_skew_growth (z p d : ℝ) (hp : 1 < p) (hz : 0 < z)
    (hdet : 0 < (FixedPoints.GC4.gramScatter (fourRows z p d)).det)
    (hcert : CenteringCertificate z p d) :
    1 + 1 / 4 * ((p - 1) / (p + 1)) ^ 2 ≤
      ((FixedPoints.GC4.gramScatter (fourRows z p d) 0 0 * z +
        FixedPoints.GC4.gramScatter (fourRows z p d) 0 1) /
        Real.sqrt (FixedPoints.GC4.gramScatter (fourRows z p d)).det) / z := by
  obtain ⟨U, V, beta, hU, hV, hUV, hUsq, hVsq, hlo, hhi, hcross⟩ := hcert
  obtain ⟨hD, hD2, htrace⟩ := gramScatter_sqrt_det_bounds _ (fourRows_unit z p d) hdet
  apply fourline_skew_growth p d _ _ _ z _ U V beta hp hz hD hD2 htrace
    hU hV hUV hUsq hVsq hlo hhi
  rw [← skew_scatter_trace_entries]
  exact fourRows_center_identity z p d beta hz.ne' hcross

lemma fourRows_metric_det_tendsto_zero (p : ℝ) (z d : ℕ → ℝ)
    (hp : 1 < p) (hz0 : 0 < z 0) (hd : ∀ n, 0 < d n)
    (hdet : ∀ n, 0 < (FixedPoints.GC4.gramScatter (fourRows (z n) p (d n))).det)
    (hcert : ∀ n, CenteringCertificate (z n) p (d n))
    (hstep : ∀ n, z (n + 1) =
      (FixedPoints.GC4.gramScatter (fourRows (z n) p (d n)) 0 0 * z n +
        FixedPoints.GC4.gramScatter (fourRows (z n) p (d n)) 0 1) /
        Real.sqrt (FixedPoints.GC4.gramScatter (fourRows (z n) p (d n))).det) :
    Tendsto (fun n => (normalizedMetric (z n) (d n)).det) atTop (nhds 0) := by
  have hrate : 0 < 1 + 1 / 4 * ((p - 1) / (p + 1)) ^ 2 := by positivity
  have hz : ∀ n, 0 < z n := by
    intro n
    induction n with
    | zero => exact hz0
    | succ n ih =>
      have hb := fourRows_skew_growth (z n) p (d n) hp ih (hdet n) (hcert n)
      rw [← hstep n] at hb
      have hh := (le_div_iff₀ ih).mp hb
      exact lt_of_lt_of_le (mul_pos hrate ih) hh
  apply normalizedMetric_det_tendsto_zero z d hd
  apply skew_tendsto_atTop p z hp hz0
  intro n
  have hb := fourRows_skew_growth (z n) p (d n) hp (hz n) (hdet n) (hcert n)
  rw [← hstep n] at hb
  exact (le_div_iff₀ (hz n)).mp hb

noncomputable def pairDifference (z r : ℝ) : Fin 2 → ℝ :=
  circleRow (z + r) - circleRow (z - r)

lemma pairDifference_norm_sq (z r : ℝ) :
    pairDifference z r 0 ^ 2 + pairDifference z r 1 ^ 2 =
      2 * (1 - radialSkew z r) := by
  have ha := circleRow_unit (z + r)
  have hb := circleRow_unit (z - r)
  have hab := circleRow_pair_dot z r
  simp only [Fin.sum_univ_two, dotProduct] at ha hb hab
  simp only [pairDifference, Pi.sub_apply]
  nlinarith only [ha, hb, hab]

lemma radialSkew_mem_Ioo (z r : ℝ) (hr : 0 < r) :
    -1 < radialSkew z r ∧ radialSkew z r < 1 := by
  have hden : 0 < (1 + z ^ 2 - r ^ 2) ^ 2 + 4 * r ^ 2 := by positivity
  have hs : radialSkew z r ^ 2 < 1 := by
    rw [radialSkew, div_pow, Real.sq_sqrt hden.le]
    apply (div_lt_one hden).mpr
    nlinarith [sq_pos_of_pos hr]
  constructor <;> nlinarith [sq_nonneg (radialSkew z r - 1),
    sq_nonneg (radialSkew z r + 1)]

lemma pairDifference_second_neg (z r : ℝ) (hz : 0 < z) (hr : 0 < r) :
    pairDifference z r 1 < 0 := by
  have hA : 0 < Real.sqrt (1 + (z + r) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < Real.sqrt (1 + (z - r) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hab : Real.sqrt (1 + (z - r) ^ 2) < Real.sqrt (1 + (z + r) ^ 2) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith [mul_pos hz hr]
  have hi := (one_div_lt_one_div hA hB).mpr hab
  simpa [pairDifference, circleRow, sub_neg] using hi

lemma pairDifference_first_pos (z r : ℝ) (hz : 0 < z) (hr : 0 < r) :
    0 < pairDifference z r 0 := by
  have hA : 0 < Real.sqrt (1 + (z + r) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < Real.sqrt (1 + (z - r) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hAsq := Real.sq_sqrt (show 0 ≤ 1 + (z + r) ^ 2 by positivity)
  have hBsq := Real.sq_sqrt (show 0 ≤ 1 + (z - r) ^ 2 by positivity)
  have hab : (z - r) / Real.sqrt (1 + (z - r) ^ 2) <
      (z + r) / Real.sqrt (1 + (z + r) ^ 2) := by
    apply (div_lt_div_iff₀ hB hA).mpr
    have hleft : 0 < (z + r) * Real.sqrt (1 + (z - r) ^ 2) :=
      mul_pos (by linarith) hB
    have heq : ((z + r) * Real.sqrt (1 + (z - r) ^ 2)) ^ 2 -
        ((z - r) * Real.sqrt (1 + (z + r) ^ 2)) ^ 2 = 4 * z * r := by
      rw [mul_pow, mul_pow, hAsq, hBsq]
      ring
    nlinarith [mul_pos hz hr]
  simpa [pairDifference, circleRow, sub_pos] using hab

lemma pairDifference_skew_positive (z r : ℝ) (hz : 0 < z) (hr : 0 < r) :
    0 < pairDifference z r 0 + pairDifference z r 1 / z := by
  have hA : 0 < Real.sqrt (1 + (z + r) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < Real.sqrt (1 + (z - r) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hAsq := Real.sq_sqrt (show 0 ≤ 1 + (z + r) ^ 2 by positivity)
  have hBsq := Real.sq_sqrt (show 0 ≤ 1 + (z - r) ^ 2 by positivity)
  have hfirst : 0 < (1 + z ^ 2 + z * r) * Real.sqrt (1 + (z - r) ^ 2) := by positivity
  have hcmp : (1 + z ^ 2 - z * r) * Real.sqrt (1 + (z + r) ^ 2) <
      (1 + z ^ 2 + z * r) * Real.sqrt (1 + (z - r) ^ 2) := by
    have heq : ((1 + z ^ 2 + z * r) * Real.sqrt (1 + (z - r) ^ 2)) ^ 2 -
        ((1 + z ^ 2 - z * r) * Real.sqrt (1 + (z + r) ^ 2)) ^ 2 =
          4 * z * r ^ 3 := by
      rw [mul_pow, mul_pow, hAsq, hBsq]
      ring
    nlinarith [mul_pos hz (pow_pos hr 3)]
  have heq : pairDifference z r 0 + pairDifference z r 1 / z =
      ((1 + z ^ 2 + z * r) * Real.sqrt (1 + (z - r) ^ 2) -
        (1 + z ^ 2 - z * r) * Real.sqrt (1 + (z + r) ^ 2)) /
      (z * Real.sqrt (1 + (z + r) ^ 2) * Real.sqrt (1 + (z - r) ^ 2)) := by
    simp only [pairDifference, circleRow, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  rw [heq]
  exact div_pos (sub_pos.mpr hcmp) (mul_pos (mul_pos hz hA) hB)

noncomputable def eigenPlus (z h : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  (v 0 + (h - z) * v 1) / Real.sqrt (1 + (h - z) ^ 2)

noncomputable def eigenMinus (z h : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  ((h - z) * v 0 - v 1) / Real.sqrt (1 + (h - z) ^ 2)

lemma eigen_sum_sq (z h : ℝ) (v : Fin 2 → ℝ) :
    eigenPlus z h v ^ 2 + eigenMinus z h v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have hn : 0 < 1 + (h - z) ^ 2 := by positivity
  simp only [eigenPlus, eigenMinus, div_pow, Real.sq_sqrt hn.le]
  field_simp
  ring

lemma eigen_skewForm (z h : ℝ) (hz : z ≠ 0) (hh : h ^ 2 = 1 + z ^ 2)
    (v w : Fin 2 → ℝ) :
    skewForm z v w = h / z *
      (eigenPlus z h v * eigenPlus z h w - eigenMinus z h v * eigenMinus z h w) := by
  have hn : 0 < 1 + (h - z) ^ 2 := by positivity
  have heq : eigenPlus z h v * eigenPlus z h w - eigenMinus z h v * eigenMinus z h w =
      ((v 0 + (h - z) * v 1) * (w 0 + (h - z) * w 1) -
      ((h - z) * v 0 - v 1) * ((h - z) * w 0 - w 1)) / (1 + (h - z) ^ 2) := by
    rw [eigenPlus, eigenPlus, eigenMinus, eigenMinus]
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← sq, Real.sq_sqrt hn.le]
  rw [heq, skewForm]
  field_simp
  linear_combination
    ((h - z) * (v 0 * w 0 - v 1 * w 1) - (v 0 * w 1 + v 1 * w 0)) * hh

lemma eigen_pair_positive (z r h : ℝ) (hz : 0 < z) (hr : 0 < r)
    (hh0 : 0 < h) (hh : h ^ 2 = 1 + z ^ 2) :
    0 < eigenPlus z h (pairDifference z r) ∧
      0 < eigenMinus z h (pairDifference z r) := by
  have hs : 0 < h - z := by nlinarith
  have hsz : (h - z) * z < 1 := by nlinarith [mul_pos hs hs]
  have hslt : h - z < 1 / z := (lt_div_iff₀ hz).mpr (by nlinarith only [hsz])
  have hx := pairDifference_first_pos z r hz hr
  have hy := pairDifference_second_neg z r hz hr
  have hskew := pairDifference_skew_positive z r hz hr
  have hN : 0 < Real.sqrt (1 + (h - z) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · apply div_pos _ hN
    have hprod := mul_pos (sub_pos.mpr hslt) (neg_pos.mpr hy)
    rw [div_eq_mul_inv] at hskew
    simp only [one_div] at hprod
    nlinarith only [hskew, hprod]
  · exact div_pos (by nlinarith [mul_pos hs hx]) hN

lemma eigen_pair_squares (z r h : ℝ) (hz : 0 < z) (hh0 : 0 < h)
    (hh : h ^ 2 = 1 + z ^ 2) :
    eigenPlus z h (pairDifference z r) ^ 2 =
      (1 - radialSkew z r) * (1 - (z / h) * radialSkew z r) ∧
    eigenMinus z h (pairDifference z r) ^ 2 =
      (1 - radialSkew z r) * (1 + (z / h) * radialSkew z r) := by
  have hnorm := eigen_sum_sq z h (pairDifference z r)
  rw [pairDifference_norm_sq] at hnorm
  have hform := eigen_skewForm z h hz.ne' hh (pairDifference z r) (pairDifference z r)
  have hquad := skewForm_pair_difference z r hz.ne'
  change skewForm z (pairDifference z r) (pairDifference z r) = _ at hquad
  rw [hquad] at hform
  have hw : h * (eigenPlus z h (pairDifference z r) ^ 2 -
      eigenMinus z h (pairDifference z r) ^ 2) =
        z * (-2 * radialSkew z r * (1 - radialSkew z r)) := by
    field_simp [hz.ne'] at hform
    nlinarith only [hform]
  constructor
  · field_simp [hh0.ne']
    linear_combination h / 2 * hnorm + 1 / 2 * hw
  · field_simp [hh0.ne']
    linear_combination h / 2 * hnorm - 1 / 2 * hw

lemma positive_product_from_squares (a b U P : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (heq : a ^ 2 * b ^ 2 = U ^ 2 * P ^ 2) : a * b = U * P := by
  have hab := mul_nonneg ha hb
  have hUP := mul_nonneg hU hP
  nlinarith only [heq, hab, hUP, sq_nonneg (a * b - U * P)]

lemma eigen_pair_cross_formula (z r s h U P Q : ℝ)
    (hz : 0 < z) (hr : 0 < r) (hs : 0 < s) (hh0 : 0 < h)
    (hh : h ^ 2 = 1 + z ^ 2)
    (hU : 0 ≤ U) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hUsq : U ^ 2 = (1 - radialSkew z r) * (1 - radialSkew z s))
    (hPsq : P ^ 2 = (1 - (z / h) * radialSkew z r) *
      (1 - (z / h) * radialSkew z s))
    (hQsq : Q ^ 2 = (1 + (z / h) * radialSkew z r) *
      (1 + (z / h) * radialSkew z s)) :
    skewForm z (pairDifference z r) (pairDifference z s) = (h / z) * U * (P - Q) := by
  have ⟨har, hbr⟩ := eigen_pair_positive z r h hz hr hh0 hh
  have ⟨has, hbs⟩ := eigen_pair_positive z s h hz hs hh0 hh
  have ⟨hasqr, hbsqr⟩ := eigen_pair_squares z r h hz hh0 hh
  have ⟨hasqs, hbsqs⟩ := eigen_pair_squares z s h hz hh0 hh
  have hA : eigenPlus z h (pairDifference z r) * eigenPlus z h (pairDifference z s) = U * P := by
    apply positive_product_from_squares _ _ U P har.le has.le hU hP
    rw [hasqr, hasqs, hUsq, hPsq]
    ring
  have hB : eigenMinus z h (pairDifference z r) * eigenMinus z h (pairDifference z s) = U * Q := by
    apply positive_product_from_squares _ _ U Q hbr.le hbs.le hU hQ
    rw [hbsqr, hbsqs, hUsq, hQsq]
    ring
  rw [eigen_skewForm z h hz.ne' hh, hA, hB]
  ring

lemma paired_radicals_product (k l U V : ℝ)
    (hk : -1 ≤ k ∧ k ≤ 1) (hl : -1 ≤ l ∧ l ≤ 1)
    (hU : U ^ 2 = (1-k)*(1-l)) (hV : V ^ 2 = (1+k)*(1+l))
    (_hU0 : 0 ≤ U) (_hV0 : 0 ≤ V) : U * V ≤ 1-k*l := by
  have hbase : 0 ≤ 1-k*l := by
    nlinarith [mul_nonneg (show 0 ≤ 1-k by linarith) (show 0 ≤ 1+l by linarith),
      mul_nonneg (show 0 ≤ 1+k by linarith) (show 0 ≤ 1-l by linarith)]
  have hprod : (U*V)^2 = (1-k)*(1-l)*(1+k)*(1+l) := by
    rw [mul_pow, hU, hV]
    ring
  nlinarith [sq_nonneg (k-l), mul_nonneg _hU0 _hV0]

lemma paired_radicals_denominator (k l t U V A B : ℝ)
    (hk : -1 ≤ k ∧ k ≤ 1) (hl : -1 ≤ l ∧ l ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ 1)
    (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hU : U^2 = (1-k)*(1-l)) (hV : V^2 = (1+k)*(1+l))
    (hA : A^2 = (1-t*k)*(1-t*l)) (hB : B^2 = (1+t*k)*(1+t*l)) :
    U + V ≤ A + B ∧ A + B ≤ 2 := by
  have hUV := paired_radicals_product k l U V hk hl hU hV hU0 hV0
  have htk : -1 ≤ t*k ∧ t*k ≤ 1 := by
    constructor
    · have h := mul_le_mul_of_nonneg_left hk.1 ht.1
      nlinarith
    · exact (mul_le_mul_of_nonneg_left hk.2 ht.1).trans (by simpa using ht.2)
  have htl : -1 ≤ t*l ∧ t*l ≤ 1 := by
    constructor
    · have h := mul_le_mul_of_nonneg_left hl.1 ht.1
      nlinarith
    · exact (mul_le_mul_of_nonneg_left hl.2 ht.1).trans (by simpa using ht.2)
  have hAB := paired_radicals_product (t*k) (t*l) A B htk htl hA hB hA0 hB0
  constructor
  · have ha : 0 ≤ (1+t)/2 := by linarith
    have hb : 0 ≤ (1-t)/2 := by linarith
    have hgain : 0 ≤ 2*((1+t)/2)*((1-t)/2)*(1-k*l-U*V) := by positivity
    have hidA : A^2 - (((1+t)/2)*U + ((1-t)/2)*V)^2 =
        2*((1+t)/2)*((1-t)/2)*(1-k*l-U*V) := by
      linear_combination hA - ((1+t)/2)^2*hU - ((1-t)/2)^2*hV
    have hidB : B^2 - (((1-t)/2)*U + ((1+t)/2)*V)^2 =
        2*((1+t)/2)*((1-t)/2)*(1-k*l-U*V) := by
      linear_combination hB - ((1-t)/2)^2*hU - ((1+t)/2)^2*hV
    have hlowA : ((1+t)/2)*U + ((1-t)/2)*V ≤ A := by nlinarith only [hidA, hgain, hA0]
    have hlowB : ((1-t)/2)*U + ((1+t)/2)*V ≤ B := by nlinarith only [hidB, hgain, hB0]
    linarith only [hlowA, hlowB]
  · nlinarith only [hAB, hA, hB, hA0, hB0]

lemma centeringCertificate_of_pos (z p d : ℝ) (hz : 0 < z) (hp : 1 < p) (hd : 0 < d) :
    CenteringCertificate z p d := by
  let h := Real.sqrt (1 + z ^ 2)
  let t := z / h
  let k := radialSkew z (p * d)
  let l := radialSkew z d
  let U := Real.sqrt ((1 - k) * (1 - l))
  let V := Real.sqrt ((1 + k) * (1 + l))
  let P := Real.sqrt ((1 - t * k) * (1 - t * l))
  let Q := Real.sqrt ((1 + t * k) * (1 + t * l))
  have hh0 : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hh : h ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hzh : z < h := by nlinarith
  have ht0 : 0 < t := div_pos hz hh0
  have ht1 : t < 1 := (div_lt_one hh0).mpr hzh
  have hpd : 0 < p * d := mul_pos (by linarith) hd
  have hk : -1 < k ∧ k < 1 := radialSkew_mem_Ioo z (p * d) hpd
  have hl : -1 < l ∧ l < 1 := radialSkew_mem_Ioo z d hd
  have htk : -1 < t * k ∧ t * k < 1 := by
    constructor
    · have hm := mul_lt_mul_of_pos_left hk.1 ht0
      nlinarith
    · have hm := mul_lt_mul_of_pos_left hk.2 ht0
      linarith
  have htl : -1 < t * l ∧ t * l < 1 := by
    constructor
    · have hm := mul_lt_mul_of_pos_left hl.1 ht0
      nlinarith
    · have hm := mul_lt_mul_of_pos_left hl.2 ht0
      linarith
  have hU0 : 0 < U := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hV0 : 0 < V := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hP0 : 0 < P := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hQ0 : 0 < Q := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hUsq : U ^ 2 = (1 - k) * (1 - l) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hVsq : V ^ 2 = (1 + k) * (1 + l) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hPsq : P ^ 2 = (1 - t * k) * (1 - t * l) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hQsq : Q ^ 2 = (1 + t * k) * (1 + t * l) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hUV : 0 < U + V := add_pos hU0 hV0
  have hPQ : 0 < P + Q := add_pos hP0 hQ0
  have ⟨hloD, hhiD⟩ := paired_radicals_denominator k l t U V P Q
    ⟨hk.1.le, hk.2.le⟩ ⟨hl.1.le, hl.2.le⟩ ⟨ht0.le, ht1.le⟩
    hU0.le hV0.le hP0.le hQ0.le hUsq hVsq hPsq hQsq
  refine ⟨U, V, 2 * U / (P + Q), hU0.le, hV0.le, hUV, hUsq, hVsq, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hPQ).mpr
    nlinarith [mul_nonneg hU0.le (sub_nonneg.mpr hhiD)]
  · exact div_le_div_of_nonneg_left (by positivity) hUV hloD
  · have hcross := eigen_pair_cross_formula z (p * d) d h U P Q hz hpd hd hh0 hh
      hU0.le hP0.le hQ0.le hUsq hPsq hQsq
    change skewForm z (pairDifference z (p * d)) (pairDifference z d) =
      -(2 * U / (P + Q)) * (k + l)
    rw [hcross]
    have hdiff : (P - Q) * (P + Q) = -2 * (z / h) * (k + l) := by
      change P ^ 2 = (1 - (z / h) * k) * (1 - (z / h) * l) at hPsq
      change Q ^ 2 = (1 + (z / h) * k) * (1 + (z / h) * l) at hQsq
      nlinarith only [hPsq, hQsq]
    have hw : h * ((P - Q) * (P + Q)) = -2 * z * (k + l) := by
      field_simp [hh0.ne'] at hdiff
      nlinarith only [hdiff]
    field_simp [hz.ne', hPQ.ne']
    linear_combination hw

lemma fourRows_skew_growth_of_pos (z p d : ℝ) (hp : 1 < p) (hz : 0 < z) (hd : 0 < d)
    (hdet : 0 < (FixedPoints.GC4.gramScatter (fourRows z p d)).det) :
    1 + 1 / 4 * ((p - 1) / (p + 1)) ^ 2 ≤
      ((FixedPoints.GC4.gramScatter (fourRows z p d) 0 0 * z +
        FixedPoints.GC4.gramScatter (fourRows z p d) 0 1) /
        Real.sqrt (FixedPoints.GC4.gramScatter (fourRows z p d)).det) / z :=
  fourRows_skew_growth z p d hp hz hdet (centeringCertificate_of_pos z p d hz hp hd)

lemma fourRows_metric_det_tendsto_zero_of_pos (p : ℝ) (z d : ℕ → ℝ)
    (hp : 1 < p) (hz : ∀ n, 0 < z n) (hd : ∀ n, 0 < d n)
    (hdet : ∀ n, 0 < (FixedPoints.GC4.gramScatter (fourRows (z n) p (d n))).det)
    (hstep : ∀ n, z (n + 1) =
      (FixedPoints.GC4.gramScatter (fourRows (z n) p (d n)) 0 0 * z n +
        FixedPoints.GC4.gramScatter (fourRows (z n) p (d n)) 0 1) /
        Real.sqrt (FixedPoints.GC4.gramScatter (fourRows (z n) p (d n))).det) :
    Tendsto (fun n => (normalizedMetric (z n) (d n)).det) atTop (nhds 0) :=
  fourRows_metric_det_tendsto_zero p z d hp (hz 0) hd hdet
    (fun n => centeringCertificate_of_pos _ _ _ (hz n) hp (hd n)) hstep

lemma fourRows_metric_det_tendsto_zero_initial (p : ℝ) (z d : ℕ → ℝ)
    (hp : 1 < p) (hz0 : 0 < z 0) (hd : ∀ n, 0 < d n)
    (hdet : ∀ n, 0 < (FixedPoints.GC4.gramScatter (fourRows (z n) p (d n))).det)
    (hstep : ∀ n, z (n + 1) =
      (FixedPoints.GC4.gramScatter (fourRows (z n) p (d n)) 0 0 * z n +
        FixedPoints.GC4.gramScatter (fourRows (z n) p (d n)) 0 1) /
        Real.sqrt (FixedPoints.GC4.gramScatter (fourRows (z n) p (d n))).det) :
    Tendsto (fun n => (normalizedMetric (z n) (d n)).det) atTop (nhds 0) := by
  have hrate : 0 < 1 + 1 / 4 * ((p - 1) / (p + 1)) ^ 2 := by positivity
  have hz : ∀ n, 0 < z n := by
    intro n
    induction n with
    | zero => exact hz0
    | succ n ih =>
      have hb := fourRows_skew_growth_of_pos (z n) p (d n) hp ih (hd n) (hdet n)
      rw [← hstep n] at hb
      have hh := (le_div_iff₀ ih).mp hb
      exact lt_of_lt_of_le (mul_pos hrate ih) hh
  exact fourRows_metric_det_tendsto_zero_of_pos p z d hp hz hd hdet hstep

end FourLines

lemma rownorm_row_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rownorm A i = (Real.sqrt (A i ⬝ᵥ A i))⁻¹ • A i := by
  ext j
  simp only [rownorm, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, pow_two, div_eq_mul_inv, mul_comm]

lemma vector_length_pos {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < Real.sqrt (v ⬝ᵥ v) := by
  apply Real.sqrt_pos.mpr
  exact lt_of_le_of_ne (show 0 ≤ v ⬝ᵥ v from Finset.sum_nonneg (fun i _ => mul_self_nonneg _)) (Ne.symm (dotProduct_self_eq_zero.not.mpr hv))

lemma rownorm_span {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Submodule.span ℝ {rownorm A i} = Submodule.span ℝ {A i} := by
  rw [rownorm_row_smul]
  by_cases hi : A i = 0
  · simp [hi]
  · apply Submodule.span_singleton_smul_eq
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (vector_length_pos (A i) hi).ne')

lemma rownorm_mul_span_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : Function.Injective B.vecMulLinear)
    (i j : Fin m) :
    Submodule.span ℝ {rownorm (X * B) i} = Submodule.span ℝ {rownorm (X * B) j} ↔
      Submodule.span ℝ {X i} = Submodule.span ℝ {X j} := by
  rw [rownorm_span, rownorm_span]
  change Submodule.span ℝ {B.vecMulLinear (X i)} =
      Submodule.span ℝ {B.vecMulLinear (X j)} ↔ _
  rw [← Set.image_singleton, ← Set.image_singleton,
    ← Submodule.map_span, ← Submodule.map_span]
  exact (Submodule.map_injective_of_injective hB).eq_iff

lemma positive_smul_unit_injective {n : ℕ} (x y : Fin n → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (heq : a • x = b • y) : x = y := by
  have hnorm := congrArg (fun v : Fin n → ℝ => v ⬝ᵥ v) heq
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hy, mul_one] at hnorm
  have hab : a = b := by nlinarith
  rw [← hab] at heq
  exact (smul_right_injective _ ha.ne') heq

lemma rownorm_mul_eq_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hX : ∀ i, X i ⬝ᵥ X i = 1) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : Function.Injective B.vecMulLinear) (i j : Fin m) :
    rownorm (X * B) i = rownorm (X * B) j ↔ X i = X j := by
  have hne (k : Fin m) : (X * B) k ≠ 0 := by
    intro hz
    have hx : X k = 0 := hB (by simpa only [Matrix.vecMulLinear_apply, map_zero, Matrix.mul_apply_eq_vecMul] using hz)
    have hk := hX k
    simp [hx] at hk
  constructor
  · intro heq
    rw [rownorm_row_smul, rownorm_row_smul] at heq
    have hlin : (Real.sqrt ((X * B) i ⬝ᵥ (X * B) i))⁻¹ • X i =
        (Real.sqrt ((X * B) j ⬝ᵥ (X * B) j))⁻¹ • X j := by
      apply hB
      simpa only [map_smul, Matrix.vecMulLinear_apply, Matrix.mul_apply_eq_vecMul] using heq
    exact positive_smul_unit_injective (X i) (X j) (hX i) (hX j) _ _
      (inv_pos.mpr (vector_length_pos _ (hne i)))
      (inv_pos.mpr (vector_length_pos _ (hne j))) hlin
  · intro heq
    rw [rownorm_row_smul, rownorm_row_smul]
    have hab : (X * B) i = (X * B) j := congrArg B.vecMulLinear heq
    rw [hab]


lemma rownorm_mul_antipodal_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hX : ∀ i, X i ⬝ᵥ X i = 1) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : Function.Injective B.vecMulLinear) (i j : Fin m) :
    rownorm (X * B) i = -rownorm (X * B) j ↔ X i = -X j := by
  have hne (k : Fin m) : (X * B) k ≠ 0 := by
    intro hz
    have hx : X k = 0 := hB (by simpa only [Matrix.vecMulLinear_apply, map_zero, Matrix.mul_apply_eq_vecMul] using hz)
    have hk := hX k
    simp [hx] at hk
  constructor
  · intro heq
    rw [rownorm_row_smul, rownorm_row_smul, ← smul_neg] at heq
    have hlin : (Real.sqrt ((X * B) i ⬝ᵥ (X * B) i))⁻¹ • X i =
        (Real.sqrt ((X * B) j ⬝ᵥ (X * B) j))⁻¹ • (-X j) := by
      apply hB
      simpa only [map_smul, map_neg, Matrix.vecMulLinear_apply, Matrix.mul_apply_eq_vecMul] using heq
    exact positive_smul_unit_injective (X i) (-X j) (hX i)
      (by simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using hX j) _ _
      (inv_pos.mpr (vector_length_pos _ (hne i)))
      (inv_pos.mpr (vector_length_pos _ (hne j))) hlin
  · intro heq
    rw [rownorm_row_smul, rownorm_row_smul]
    have hab : (X * B) i = -(X * B) j := by
      simpa only [map_neg, Matrix.vecMulLinear_apply, Matrix.mul_apply_eq_vecMul] using congrArg B.vecMulLinear heq
    rw [hab]
    simp only [neg_dotProduct, dotProduct_neg, neg_neg, smul_neg]


lemma rownorm_gram_entry {n : ℕ} (A : Matrix (Fin 4) (Fin n) ℝ) (i j : Fin 4) :
    (rownorm A * (rownorm A)ᵀ) i j = (A * Aᵀ) i j /
      (Real.sqrt (∑ k, A i k ^ 2) * Real.sqrt (∑ k, A j k ^ 2)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rownorm, Matrix.of_apply,
    div_mul_div_comm, Finset.sum_div]

lemma rownorm_gram_of_covariance {n : ℕ}
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (A : Matrix (Fin 4) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (hA : A * Aᵀ = c • (R * H 4 * R)) : AreGramVectors (pearson R) (rownorm A) := by
  have hlen (i : Fin 4) : (∑ k, A i k ^ 2) = c * rowLenSq R i := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two, rowLenSq,
      Matrix.smul_apply, smul_eq_mul] using congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i) hA
  have hroot (i : Fin 4) : Real.sqrt (∑ k, A i k ^ 2) = Real.sqrt c * rowLen R i := by
    rw [hlen, Real.sqrt_mul hc.le]
    rfl
  have hgram : pearson R = rownorm A * (rownorm A)ᵀ := by
    ext i j
    rw [rownorm_gram_entry, hA, hroot, hroot]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show (Real.sqrt c * rowLen R i) * (Real.sqrt c * rowLen R j) =
        c * (rowLen R i * rowLen R j) by
      calc
        _ = (Real.sqrt c * Real.sqrt c) * (rowLen R i * rowLen R j) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hc.le]]
    rw [mul_div_mul_left _ _ hc.ne']
    simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  refine ⟨hgram, ?_⟩
  intro i
  have hdiag := ((FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 R hR).2.1 i
  rw [hgram] at hdiag
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hdiag

lemma rownorm_update_of_scaled_scatter {n : ℕ}
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (Y : Matrix (Fin 4) (Fin n) ℝ) (hY : AreGramVectors R Y)
    (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (hB : B * Bᵀ = c • gramScatter Y) :
    AreGramVectors (pearson R) (rownorm (Y * B)) := by
  apply rownorm_gram_of_covariance R hR (Y * B) c hc
  calc
    (Y * B) * (Y * B)ᵀ = Y * (B * Bᵀ) * Yᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = c • (R * H 4 * R) := by
      rw [hB, hY.1]
      simp only [Matrix.mul_smul, Matrix.smul_mul, gramScatter, Matrix.mul_assoc]


-- ROWSTEP-BEGIN
open scoped MatrixOrder in
lemma posDef_sqrt_vecMul_injective (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S.PosDef) : Function.Injective (CFC.sqrt S).vecMulLinear := by
  have heq : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have hdet : (CFC.sqrt S).det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at heq
    exact hS.det_pos.ne' heq.symm
  have hi := Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (CFC.sqrt S)).mpr (isUnit_iff_ne_zero.mpr hdet))
  simpa only [Matrix.coe_vecMulLinear] using hi

open scoped MatrixOrder in
lemma planar_row_step (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : NaturalDomain R) (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : AreGramVectors R Y) (hr : (pearson R).rank = 2) :
    ∃ Z : Matrix (Fin 4) (Fin 2) ℝ,
      AreGramVectors (pearson R) Z ∧
      (∀ i j, Submodule.span ℝ {Z i} = Submodule.span ℝ {Z j} ↔
        Submodule.span ℝ {Y i} = Submodule.span ℝ {Y j}) ∧
      (∀ i j, Z i = Z j ↔ Y i = Y j) ∧
      (∀ i j, Z i = -Z j ↔ Y i = -Y j) := by
  have hS := scatter_posDef_of_next_rank_two R Y hY hr
  have hinj := posDef_sqrt_vecMul_injective _ hS
  have hunit (i : Fin 4) : Y i ⬝ᵥ Y i = 1 := by
    simpa only [dotProduct, pow_two] using hY.2 i
  refine ⟨rownorm (Y * CFC.sqrt (gramScatter Y)),
    FixedPoints.GC4.row_transformation_under_pearson_map 2 R Y hR hY, ?_, ?_, ?_⟩
  · exact fun i j => rownorm_mul_span_iff Y _ hinj i j
  · exact fun i j => rownorm_mul_eq_iff Y hunit _ hinj i j
  · exact fun i j => rownorm_mul_antipodal_iff Y hunit _ hinj i j


open scoped MatrixOrder in
lemma planar_gram_orbit (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ n, (R n).rank = 2)
    (X : Matrix (Fin 4) (Fin 2) ℝ) (hX : AreGramVectors (R 0) X) :
    ∃ Y : ℕ → Matrix (Fin 4) (Fin 2) ℝ,
      Y 0 = X ∧
      (∀ n, AreGramVectors (R n) (Y n)) ∧
      (∀ n i j, Submodule.span ℝ {Y n i} = Submodule.span ℝ {Y n j} ↔
        Submodule.span ℝ {X i} = Submodule.span ℝ {X j}) ∧
      (∀ n i j, Y n i = Y n j ↔ X i = X j) ∧
      (∀ n i j, Y n i = -Y n j ↔ X i = -X j) := by
  let Y : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
    Nat.rec X (fun _ A => rownorm (A * CFC.sqrt (gramScatter A)))
  have hzero : Y 0 = X := rfl
  have hsucc (n : ℕ) : Y (n + 1) = rownorm (Y n * CFC.sqrt (gramScatter (Y n))) := rfl
  have hgram (n : ℕ) : AreGramVectors (R n) (Y n) := by
    induction n with
    | zero => exact hX
    | succ n ih =>
      rw [hsucc, hR.2]
      exact FixedPoints.GC4.row_transformation_under_pearson_map 2 (R n) (Y n) (hR.1 n) ih
  have hinj (n : ℕ) : Function.Injective (CFC.sqrt (gramScatter (Y n))).vecMulLinear := by
    apply posDef_sqrt_vecMul_injective
    apply scatter_posDef_of_next_rank_two (R n) (Y n) (hgram n)
    rw [← hR.2]
    exact hr (n + 1)
  have hunit (n : ℕ) (i : Fin 4) : Y n i ⬝ᵥ Y n i = 1 := by
    simpa only [dotProduct, pow_two] using (hgram n).2 i
  refine ⟨Y, hzero, hgram, ?_, ?_, ?_⟩
  · intro n i j
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hsucc]
      exact (rownorm_mul_span_iff (Y n) _ (hinj n) i j).trans ih
  · intro n i j
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hsucc]
      exact (rownorm_mul_eq_iff (Y n) (hunit n) _ (hinj n) i j).trans ih
  · intro n i j
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hsucc]
      exact (rownorm_mul_antipodal_iff (Y n) (hunit n) _ (hinj n) i j).trans ih


noncomputable def fourCanonicalRows (p : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![p, 1; p, -1; -1, 1; -1, -1]

lemma negative_pair_canonical_parameters (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcross : a*d < b*c) :
    ∃ w p : ℝ, 1 < w ∧ 1 < p ∧
      a*d*w^2 = b*c ∧ p*(w-1) = w+1 := by
  let w := Real.sqrt (b*c/(a*d))
  have hw : 1 < w := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr
    apply (lt_div_iff₀ (mul_pos ha hd)).mpr
    simpa using hcross
  have hw2 : w^2 = b*c/(a*d) := Real.sq_sqrt (by positivity)
  refine ⟨w, (w+1)/(w-1), hw, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ (by linarith : 0 < w-1)).mpr
    linarith
  · rw [hw2]
    field_simp
  · exact div_mul_cancel₀ _ (by linarith)

lemma negative_pair_canonical (q₁ q₂ : Fin 2 → ℝ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcross : a*d < b*c) (hqi : q₁ 0 * q₂ 1 - q₁ 1 * q₂ 0 ≠ 0) :
    ∃ (p : ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 4 → ℝ),
      1 < p ∧ T.det ≠ 0 ∧ (∀ i, 0 < s i) ∧
      (fun i => (![-a • q₁ - b • q₂, -c • q₁ - d • q₂, q₁, q₂] :
        Matrix (Fin 4) (Fin 2) ℝ) i) = diagonal s * fourCanonicalRows p * T := by
  obtain ⟨w,p,hw,hp,hw2,hpdef⟩ := negative_pair_canonical_parameters a b c d ha hb hc hd hcross
  have hw0 : 0 < w := by linarith
  have hwm : 0 < w-1 := by linarith
  let T : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
    if i = 0 then (w-1)/2 * (-a*q₁ j - (b/w)*q₂ j)
    else (w-1)/2 * (a*q₁ j - (b/w)*q₂ j)
  let s : Fin 4 → ℝ := ![1, c/(a*w), 1/(a*(w-1)), w/(b*(w-1))]
  have hT : T.det = ((w-1)^2*a*b/(2*w)) * (q₁ 0*q₂ 1-q₁ 1*q₂ 0) := by
    rw [Matrix.det_fin_two]
    dsimp [T]
    ring
  refine ⟨p,T,s,hp,?_,?_,?_⟩
  · rw [hT]
    exact mul_ne_zero (by positivity) hqi
  · intro i
    fin_cases i <;> dsimp [s] <;> positivity
  · have hm (i : Fin 4) (j : Fin 2) :
        (diagonal s * fourCanonicalRows p * T) i j =
          s i * (fourCanonicalRows p i 0 * T 0 j + fourCanonicalRows p i 1 * T 1 j) := by
      rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ext i j
    rw [hm]
    fin_cases i <;> norm_num [fourCanonicalRows, T, s]
    all_goals field_simp
    · linear_combination (a*q₁ j*w + b*q₂ j) * hpdef
    · linear_combination (a*c*q₁ j*w + b*c*q₂ j) * hpdef - 2*q₂ j*hw2
    · ring
    · ring


namespace FourLines
noncomputable def normalizeVector (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun j => v j / Real.sqrt (∑ k, v k ^ 2)

lemma normalizeVector_neg (v : Fin 2 → ℝ) :
    normalizeVector (-v) = -normalizeVector v := by
  ext j
  simp [normalizeVector]
  ring

lemma normalizeVector_pos_last (x y : ℝ) (hy : 0 < y) :
    normalizeVector ![x, y] = circleRow (x / y) := by
  have hs : 0 < 1 + (x / y) ^ 2 := by positivity
  have hroot : Real.sqrt (x ^ 2 + y ^ 2) = y * Real.sqrt (1 + (x / y) ^ 2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt hs.le]
    field_simp
    ring
  ext j
  fin_cases j <;> simp [normalizeVector, circleRow, hroot] <;> field_simp

noncomputable def triangular (a b D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, 0; b, D]

lemma circleRow_mul_triangular (q a b D : ℝ) :
    circleRow q ᵥ* triangular a b D =
      ![(a * q + b) / Real.sqrt (1 + q ^ 2), D / Real.sqrt (1 + q ^ 2)] := by
  ext j
  fin_cases j <;> simp [circleRow, triangular, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

lemma normalize_circleRow_triangular (q a b D : ℝ) (hD : 0 < D) :
    normalizeVector (circleRow q ᵥ* triangular a b D) = circleRow ((a * q + b) / D) := by
  rw [circleRow_mul_triangular, normalizeVector_pos_last _ _ (by positivity)]
  congr 1
  field_simp

lemma normalize_neg_circleRow_triangular (q a b D : ℝ) (hD : 0 < D) :
    normalizeVector ((-circleRow q) ᵥ* triangular a b D) = -circleRow ((a * q + b) / D) := by
  rw [Matrix.neg_vecMul, normalizeVector_neg, normalize_circleRow_triangular q a b D hD]

lemma fourRows_cholesky_update (z p d a b D : ℝ) (hD : 0 < D) :
    FixedPoints.GC4.rownorm (fourRows z p d * triangular a b D) =
      fourRows ((a * z + b) / D) p (a * d / D) := by
  have happ (i : Fin 4) :
      FixedPoints.GC4.rownorm (fourRows z p d * triangular a b D) i =
        normalizeVector (fourRows z p d i ᵥ* triangular a b D) := by
    ext j
    simp [FixedPoints.GC4.rownorm, normalizeVector, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  ext i j
  rw [congrFun (happ i) j]
  fin_cases i <;> simp [fourRows, normalize_circleRow_triangular _ _ _ _ hD,
    normalize_neg_circleRow_triangular _ _ _ _ hD]
  · congr 2
    ring
  · congr 3
    ring
  · congr 2
    ring
  · congr 3
    ring

lemma triangular_mul_transpose (a b c D : ℝ) (hD : D ^ 2 = a * c - b ^ 2) :
    triangular a b D * (triangular a b D)ᵀ = a • !![a, b; b, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triangular, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

open FixedPoints.GC4

lemma rownorm_gram_entry {n : ℕ} (A : Matrix (Fin 4) (Fin n) ℝ) (i j : Fin 4) :
    (rownorm A * (rownorm A)ᵀ) i j = (A * Aᵀ) i j /
      (Real.sqrt (∑ k, A i k ^ 2) * Real.sqrt (∑ k, A j k ^ 2)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rownorm, Matrix.of_apply,
    div_mul_div_comm, Finset.sum_div]

lemma rownorm_gram_of_covariance {n : ℕ}
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (A : Matrix (Fin 4) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (hA : A * Aᵀ = c • (R * H 4 * R)) : AreGramVectors (pearson R) (rownorm A) := by
  have hlen (i : Fin 4) : (∑ k, A i k ^ 2) = c * rowLenSq R i := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two, rowLenSq,
      Matrix.smul_apply, smul_eq_mul] using congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i) hA
  have hroot (i : Fin 4) : Real.sqrt (∑ k, A i k ^ 2) = Real.sqrt c * rowLen R i := by
    rw [hlen, Real.sqrt_mul hc.le]
    rfl
  have hgram : pearson R = rownorm A * (rownorm A)ᵀ := by
    ext i j
    rw [rownorm_gram_entry, hA, hroot, hroot]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show (Real.sqrt c * rowLen R i) * (Real.sqrt c * rowLen R j) =
        c * (rowLen R i * rowLen R j) by
      calc
        _ = (Real.sqrt c * Real.sqrt c) * (rowLen R i * rowLen R j) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hc.le]]
    rw [mul_div_mul_left _ _ hc.ne']
    simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  refine ⟨hgram, ?_⟩
  intro i
  have hdiag := ((FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 R hR).2.1 i
  rw [hgram] at hdiag
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hdiag

lemma rownorm_update_of_scaled_scatter {n : ℕ}
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (Y : Matrix (Fin 4) (Fin n) ℝ) (hY : AreGramVectors R Y)
    (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (hB : B * Bᵀ = c • gramScatter Y) :
    AreGramVectors (pearson R) (rownorm (Y * B)) := by
  apply rownorm_gram_of_covariance R hR (Y * B) c hc
  calc
    (Y * B) * (Y * B)ᵀ = Y * (B * Bᵀ) * Yᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = c • (R * H 4 * R) := by
      rw [hB, hY.1]
      simp only [Matrix.mul_smul, Matrix.smul_mul, gramScatter, Matrix.mul_assoc]

lemma gramScatter_first_pos_of_det_pos (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hdet : 0 < (gramScatter Y).det) : 0 < gramScatter Y 0 0 := by
  have ha := gramScatter_diagonal_nonneg Y 0
  have hsym := gramScatter_symmetric Y 0 1
  rw [Matrix.det_fin_two, ← hsym] at hdet
  by_contra hh
  have heq : gramScatter Y 0 0 = 0 := by linarith
  rw [heq] at hdet
  nlinarith [sq_nonneg (gramScatter Y 0 1)]

lemma fourRows_pearson_update (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (z p d : ℝ) (hY : AreGramVectors R (fourRows z p d))
    (hdet : 0 < (gramScatter (fourRows z p d)).det) :
    AreGramVectors (pearson R)
      (fourRows ((gramScatter (fourRows z p d) 0 0 * z + gramScatter (fourRows z p d) 0 1) /
          Real.sqrt (gramScatter (fourRows z p d)).det) p
        (gramScatter (fourRows z p d) 0 0 * d / Real.sqrt (gramScatter (fourRows z p d)).det)) := by
  have ha := gramScatter_first_pos_of_det_pos _ hdet
  have hD := Real.sqrt_pos.mpr hdet
  have hsym := gramScatter_symmetric (fourRows z p d) 0 1
  have hmatrix : (!![gramScatter (fourRows z p d) 0 0, gramScatter (fourRows z p d) 0 1;
      gramScatter (fourRows z p d) 0 1, gramScatter (fourRows z p d) 1 1] :
      Matrix (Fin 2) (Fin 2) ℝ) = gramScatter (fourRows z p d) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hsym]
  have hroot : Real.sqrt (gramScatter (fourRows z p d)).det ^ 2 =
      gramScatter (fourRows z p d) 0 0 * gramScatter (fourRows z p d) 1 1 -
      gramScatter (fourRows z p d) 0 1 ^ 2 := by
    rw [Real.sq_sqrt hdet.le, Matrix.det_fin_two, ← hsym, pow_two]
  have hB := triangular_mul_transpose _ _ _ _ hroot
  rw [hmatrix] at hB
  have hu := rownorm_update_of_scaled_scatter R hR (fourRows z p d) hY _ _ ha hB
  rw [fourRows_cholesky_update _ _ _ _ _ _ hD] at hu
  exact hu

noncomputable def canonicalRows (p : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![p, 1; p, -1; -1, 1; -1, -1]

lemma canonical_transform_covariance (z d : ℝ) (hd : d ≠ 0) :
    triangular d z 1 * (triangular d z 1)ᵀ = d • metric z d := by
  have heq : (1 : ℝ) ^ 2 = d * ((1 + z ^ 2) / d) - z ^ 2 := by
    field_simp
    ring
  exact triangular_mul_transpose d z ((1 + z ^ 2) / d) 1 heq

lemma canonical_mul_triangular (z p d : ℝ) :
    canonicalRows p * triangular d z 1 =
      ![![z + p * d, 1], -![z - p * d, 1], ![z - d, 1], -![z + d, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canonicalRows, triangular, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma canonical_rownorm (z p d : ℝ) :
    rownorm (canonicalRows p * triangular d z 1) = fourRows z p d := by
  rw [canonical_mul_triangular]
  have hnormal (x : ℝ) : normalizeVector ![x, 1] = circleRow x := by
    simpa using normalizeVector_pos_last x 1 (by norm_num)
  ext i j
  change normalizeVector
    (![![z + p * d, 1], -![z - p * d, 1], ![z - d, 1], -![z + d, 1]] i) j = _
  fin_cases i
  · change normalizeVector ![z + p * d, 1] j = circleRow (z + p * d) j
    rw [hnormal]
  · change normalizeVector (-![z - p * d, 1]) j = (-circleRow (z - p * d)) j
    rw [normalizeVector_neg, hnormal]
  · change normalizeVector ![z - d, 1] j = circleRow (z - d) j
    rw [hnormal]
  · change normalizeVector (-![z + d, 1]) j = (-circleRow (z + d)) j
    rw [normalizeVector_neg, hnormal]


end FourLines

lemma rownorm_eq_diagonal_mul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    rownorm X = diagonal (fun i => (Real.sqrt (∑ j, X i j ^ 2))⁻¹) * X := by
  ext i j
  simp [rownorm, Matrix.diagonal_mul, div_eq_mul_inv, mul_comm]

lemma rownorm_pos_diagonal {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) :
    rownorm (diagonal d * X) = rownorm X := by
  ext i j
  have hs : (∑ k, ((diagonal d * X) i k)^2) = (d i)^2 * ∑ k, X i k^2 := by
    simp only [diagonal_mul, mul_pow, Finset.mul_sum]
  simp only [rownorm, Matrix.of_apply, Matrix.diagonal_mul]
  rw [show (∑ k, (d i * X i k)^2) = (d i)^2 * ∑ k, X i k^2 by
    simpa only [diagonal_mul] using hs,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hd i).le]
  exact mul_div_mul_left _ _ (hd i).ne'

lemma rownorm_unit {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hX : ∀ i, ∑ j, X i j^2 = 1) : rownorm X = X := by
  ext i j
  simp [rownorm, hX]

lemma rownorm_mul_rownorm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hX : ∀ i, X i ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ) :
    rownorm (rownorm X * B) = rownorm (X * B) := by
  rw [rownorm_eq_diagonal_mul X, Matrix.mul_assoc]
  apply rownorm_pos_diagonal
  intro i
  have hp := vector_length_pos (X i) (hX i)
  simpa only [dotProduct, pow_two] using inv_pos.mpr hp

lemma rownorm_rank {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hX : ∀ i, X i ≠ 0) : (rownorm X).rank = X.rank := by
  rw [rownorm_eq_diagonal_mul]
  apply Matrix.rank_mul_eq_right_of_det_ne_zero
  rw [Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply inv_ne_zero
  have hp := vector_length_pos (X i) (hX i)
  simpa only [dotProduct, pow_two] using hp.ne'

lemma rownorm_rows_unit {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hX : ∀ i, X i ≠ 0) : ∀ i, ∑ j, rownorm X i j ^ 2 = 1 := by
  intro i
  have hp : 0 < ∑ j, X i j ^ 2 := by
    apply Real.sqrt_pos.mp
    simpa only [dotProduct, pow_two] using vector_length_pos (X i) (hX i)
  simp only [rownorm, Matrix.of_apply, div_pow, Real.sq_sqrt hp.le]
  rw [← Finset.sum_div, div_self hp.ne']

lemma rownorm_metric (X : Matrix (Fin 4) (Fin 2) ℝ)
    (hr : X.rank = 2) (hX : ∀ i, ∑ j, X i j ^ 2 = 1)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    IsPlanarMetric X (rownorm (X*B) * (rownorm (X*B))ᵀ) (B*Bᵀ) := by
  have hpsd : (B*Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B
  have hpd : (B*Bᵀ).PosDef := hpsd.posDef_iff_det_ne_zero.mpr
    (by simpa [Matrix.det_mul, Matrix.det_transpose] using mul_ne_zero hB hB)
  refine ⟨hr,hX,hpd,?_⟩
  intro i j
  rw [rownorm_gram_entry]
  have heq : (X*B)*(X*B)ᵀ = X*(B*Bᵀ)*Xᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have he (i j : Fin 4) : ((X*B)*(X*B)ᵀ) i j = X i ⬝ᵥ (B*Bᵀ) *ᵥ X j := by
    rw [heq, matrix_metric_entry]
  rw [he i j]
  have hdiag (i : Fin 4) : (∑ k, (X*B) i k ^ 2) = X i ⬝ᵥ (B*Bᵀ) *ᵥ X i := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using he i i
  rw [hdiag, hdiag]


lemma centering_permute (π : Equiv.Perm (Fin 4)) : (H 4).submatrix π π = H 4 := by
  ext i j
  simp [H, Matrix.submatrix_apply, onesMat, Matrix.one_apply, π.injective.eq_iff]

lemma rowLen_permute (A : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4))
    (i : Fin 4) : rowLen (A.submatrix π π) i = rowLen A (π i) := by
  have heq : A.submatrix π π * H 4 * A.submatrix π π = (A * H 4 * A).submatrix π π := by
    calc
      _ = A.submatrix π π * (H 4).submatrix π π * A.submatrix π π := by rw [centering_permute]
      _ = _ := by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [rowLen, rowLenSq, heq, Matrix.submatrix_apply]

lemma pearson_permute (A : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) :
    pearson (A.submatrix π π) = (pearson A).submatrix π π := by
  have hdiag : diagonal (fun i => (rowLen (A.submatrix π π) i)⁻¹) =
      (diagonal (fun i => (rowLen A i)⁻¹)).submatrix π π := by
    simp only [rowLen_permute, Matrix.submatrix_diagonal_equiv]
    rfl
  rw [pearson, hdiag, ← centering_permute π]
  simp only [Matrix.submatrix_mul_equiv, pearson]

lemma legal_permute (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (π : Equiv.Perm (Fin 4)) : IsLegalOrbit (fun n => (R n).submatrix π π) := by
  constructor
  · intro n
    refine ⟨(hR.1 n).1.submatrix π, fun i => (hR.1 n).2.1 (π i), ?_⟩
    intro heq
    apply (hR.1 n).2.2
    ext i j
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A (π.symm i) (π.symm j)) heq
    simpa [Matrix.submatrix_apply, onesMat] using h
  · intro n
    change (R (n+1)).submatrix π π = pearson ((R n).submatrix π π)
    rw [hR.2, pearson_permute]

lemma convergence_of_permuted (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (π : Equiv.Perm (Fin 4))
    (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hlim : Tendsto (fun n => (R n).submatrix π π) atTop (nhds L)) :
    ∃ M ∈ FixedPointSet 4, Tendsto R atTop (nhds M) := by
  have hc : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.submatrix π.symm π.symm) := by
    unfold Matrix.submatrix
    fun_prop
  have h := (hc.tendsto L).comp hlim
  have hlim' : Tendsto R atTop (nhds (L.submatrix π.symm π.symm)) := by
    apply h.congr'
    filter_upwards [] with n
    ext i j
    simp [Matrix.submatrix_apply]
  exact ⟨_, limit_fixed R hR _ hlim', hlim'⟩


lemma separator_of_positive_first (a b c d : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 0 < a * s + b * t ∧ 0 < c * s + d * t := by
  let s := max 0 (max (-b / a) (-d / c)) + 1
  have hs : 0 < s := by
    have h := le_max_left 0 (max (-b / a) (-d / c))
    dsimp [s]
    linarith
  have hb : -b / a < s := by
    have h := (le_max_left (-b / a) (-d / c)).trans
      (le_max_right 0 (max (-b / a) (-d / c)))
    dsimp [s]
    linarith
  have hd : -d / c < s := by
    have h := (le_max_right (-b / a) (-d / c)).trans
      (le_max_right 0 (max (-b / a) (-d / c)))
    dsimp [s]
    linarith
  refine ⟨s, 1, hs, by norm_num, ?_, ?_⟩
  · have h := (div_lt_iff₀ ha).mp hb
    nlinarith
  · have h := (div_lt_iff₀ hc).mp hd
    nlinarith

lemma separator_of_positive_second (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 0 < a * s + b * t ∧ 0 < c * s + d * t := by
  obtain ⟨t, s, ht, hs, h₁, h₂⟩ := separator_of_positive_first b a d c hb hd
  exact ⟨s, t, hs, ht, by linarith, by linarith⟩

lemma four_rays_coefficient_cases (a b c d : ℝ)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hΔ : a * d - b * c ≠ 0)
    (hsep : ¬ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      0 < a * s + b * t ∧ 0 < c * s + d * t) :
    (a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0) ∨
    (a < 0 ∧ b < 0 ∧ 0 < d ∧ a * d - b * c < 0) ∨
    (c < 0 ∧ d < 0 ∧ 0 < b ∧ 0 < a * d - b * c) ∨
    (a < 0 ∧ b < 0 ∧ 0 < c ∧ 0 < a * d - b * c) ∨
    (c < 0 ∧ d < 0 ∧ 0 < a ∧ a * d - b * c < 0) ∨
    (0 < a ∧ b < 0 ∧ c < 0 ∧ 0 < d ∧ a * d - b * c < 0) ∨
    (a < 0 ∧ 0 < b ∧ 0 < c ∧ d < 0 ∧ 0 < a * d - b * c) := by
  have hnotx : ¬ (0 < a ∧ 0 < c) := fun h =>
    hsep (separator_of_positive_first a b c d h.1 h.2)
  have hnoty : ¬ (0 < b ∧ 0 < d) := fun h =>
    hsep (separator_of_positive_second a b c d h.1 h.2)
  rcases lt_or_gt_of_ne ha0 with ha | ha <;>
    rcases lt_or_gt_of_ne hb0 with hb | hb <;>
    rcases lt_or_gt_of_ne hc0 with hc | hc <;>
    rcases lt_or_gt_of_ne hd0 with hd | hd
  · exact Or.inl ⟨ha, hb, hc, hd⟩
  · exact Or.inr (Or.inl ⟨ha, hb, hd, by nlinarith [mul_pos_of_neg_of_neg hb hc, mul_neg_of_neg_of_pos ha hd]⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hc, by nlinarith [mul_pos_of_neg_of_neg ha hd, mul_neg_of_neg_of_pos hb hc]⟩)))
  · rcases lt_or_gt_of_ne hΔ with hneg | hpos
    · exact Or.inr (Or.inl ⟨ha, hb, hd, hneg⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hc, hpos⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨hc, hd, hb, by nlinarith [mul_pos_of_neg_of_neg ha hd, mul_neg_of_pos_of_neg hb hc]⟩))
  · exact False.elim (hnoty ⟨hb, hd⟩)
  · have hpos : 0 < a * d - b * c := by
      by_contra! hle
      have hneg : a * d - b * c < 0 := lt_of_le_of_ne hle hΔ
      apply hsep
      refine ⟨b - d, c - a, by linarith, by linarith, ?_, ?_⟩ <;> nlinarith
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb, hc, hd, hpos⟩)))))
  · exact False.elim (hnoty ⟨hb, hd⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hd, ha, by nlinarith [mul_neg_of_pos_of_neg ha hd, mul_pos_of_neg_of_neg hb hc]⟩))))
  · have hneg : a * d - b * c < 0 := by
      by_contra! hle
      have hpos : 0 < a * d - b * c := lt_of_le_of_ne hle (Ne.symm hΔ)
      apply hsep
      refine ⟨d - b, a - c, by linarith, by linarith, ?_, ?_⟩ <;> nlinarith
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hc, hd, hneg⟩)))))
  · exact False.elim (hnotx ⟨ha, hc⟩)
  · exact False.elim (hnotx ⟨ha, hc⟩)
  · rcases lt_or_gt_of_ne hΔ with hneg | hpos
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hd, ha, hneg⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨hc, hd, hb, hpos⟩))
  · exact False.elim (hnoty ⟨hb, hd⟩)
  · exact False.elim (hnotx ⟨ha, hc⟩)
  · exact False.elim (hnotx ⟨ha, hc⟩)


-- CONES-BEGIN
def StrictNegCone (x y z : Fin 2 → ℝ) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ z = -α • x - β • y

lemma strictNegCone_of_determinants (x y z : Fin 2 → ℝ)
    (hδ : x 0 * y 1 - x 1 * y 0 ≠ 0)
    (hα : 0 < (y 0 * z 1 - y 1 * z 0) / (x 0 * y 1 - x 1 * y 0))
    (hβ : 0 < (x 1 * z 0 - x 0 * z 1) / (x 0 * y 1 - x 1 * y 0)) :
    StrictNegCone x y z := by
  refine ⟨_, _, hα, hβ, ?_⟩
  ext i
  fin_cases i <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · change z 0 = -((y 0 * z 1 - y 1 * z 0) / (x 0 * y 1 - x 1 * y 0)) * x 0 -
      ((x 1 * z 0 - x 0 * z 1) / (x 0 * y 1 - x 1 * y 0)) * y 0
    calc
      z 0 = ((y 1 * z 0 - y 0 * z 1) * x 0 -
          (x 1 * z 0 - x 0 * z 1) * y 0) / (x 0 * y 1 - x 1 * y 0) := by
        apply (eq_div_iff hδ).mpr
        ring
      _ = _ := by ring
  · change z 1 = -((y 0 * z 1 - y 1 * z 0) / (x 0 * y 1 - x 1 * y 0)) * x 1 -
      ((x 1 * z 0 - x 0 * z 1) / (x 0 * y 1 - x 1 * y 0)) * y 1
    calc
      z 1 = ((y 1 * z 0 - y 0 * z 1) * x 1 -
          (x 1 * z 0 - x 0 * z 1) * y 1) / (x 0 * y 1 - x 1 * y 0) := by
        apply (eq_div_iff hδ).mpr
        ring
      _ = _ := by ring

lemma coordinate_shared_negative_pair (a b c d : ℝ)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hΔ : a * d - b * c ≠ 0)
    (hsep : ¬ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      0 < a * s + b * t ∧ 0 < c * s + d * t) :
    (StrictNegCone ![1, 0] ![0, 1] ![a, b] ∧ StrictNegCone ![1, 0] ![0, 1] ![c, d]) ∨
    (StrictNegCone ![1, 0] ![a, b] ![0, 1] ∧ StrictNegCone ![1, 0] ![a, b] ![c, d]) ∨
    (StrictNegCone ![1, 0] ![c, d] ![0, 1] ∧ StrictNegCone ![1, 0] ![c, d] ![a, b]) ∨
    (StrictNegCone ![0, 1] ![a, b] ![1, 0] ∧ StrictNegCone ![0, 1] ![a, b] ![c, d]) ∨
    (StrictNegCone ![0, 1] ![c, d] ![1, 0] ∧ StrictNegCone ![0, 1] ![c, d] ![a, b]) ∨
    (StrictNegCone ![a, b] ![c, d] ![1, 0] ∧ StrictNegCone ![a, b] ![c, d] ![0, 1]) := by
  rcases four_rays_coefficient_cases a b c d ha0 hb0 hc0 hd0 hΔ hsep with
    h | h | h | h | h | h | h
  · left
    constructor
    · apply strictNegCone_of_determinants <;> norm_num <;> linarith [h.1, h.2.1]
    · apply strictNegCone_of_determinants <;> norm_num <;> linarith [h.2.2.1, h.2.2.2]
  · right; left
    constructor
    · apply strictNegCone_of_determinants
      · simpa using hb0
      · simpa using div_pos_of_neg_of_neg h.1 h.2.1
      · simpa using div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) h.2.1
    · apply strictNegCone_of_determinants
      · simpa using hb0
      · simpa using div_pos_of_neg_of_neg h.2.2.2 h.2.1
      · simpa using div_pos_of_neg_of_neg (neg_neg_of_pos h.2.2.1) h.2.1
  · right; right; left
    constructor
    · apply strictNegCone_of_determinants
      · simpa using hd0
      · simpa using div_pos_of_neg_of_neg h.1 h.2.1
      · simpa using div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) h.2.1
    · apply strictNegCone_of_determinants
      · simpa using hd0
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, one_mul, sub_zero]
        apply div_pos_of_neg_of_neg _ h.2.1
        nlinarith [h.2.2.2]
      · simpa using div_pos_of_neg_of_neg (neg_neg_of_pos h.2.2.1) h.2.1
  · right; right; right; left
    constructor
    · apply strictNegCone_of_determinants
      · simpa using ha0
      · simpa using div_pos (neg_pos.mpr h.2.1) (neg_pos.mpr h.1)
      · simpa using div_pos (by norm_num : (0 : ℝ) < 1) (neg_pos.mpr h.1)
    · apply strictNegCone_of_determinants
      · simpa using ha0
      · simpa using div_pos h.2.2.2 (neg_pos.mpr h.1)
      · simpa using div_pos h.2.2.1 (neg_pos.mpr h.1)
  · right; right; right; right; left
    constructor
    · apply strictNegCone_of_determinants
      · simpa using hc0
      · simpa using div_pos (neg_pos.mpr h.2.1) (neg_pos.mpr h.1)
      · simpa using div_pos (by norm_num : (0 : ℝ) < 1) (neg_pos.mpr h.1)
    · apply strictNegCone_of_determinants
      · simpa using hc0
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, one_mul, zero_sub]
        apply div_pos _ (neg_pos.mpr h.1)
        nlinarith [h.2.2.2]
      · simpa using div_pos h.2.2.1 (neg_pos.mpr h.1)
  · right; right; right; right; right
    constructor
    · apply strictNegCone_of_determinants
      · simpa using hΔ
      · simpa using div_pos_of_neg_of_neg (neg_neg_of_pos h.2.2.2.1) h.2.2.2.2
      · simpa using div_pos_of_neg_of_neg h.2.1 h.2.2.2.2
    · apply strictNegCone_of_determinants
      · simpa using hΔ
      · simpa using div_pos_of_neg_of_neg h.2.2.1 h.2.2.2.2
      · simpa using div_pos_of_neg_of_neg (neg_neg_of_pos h.1) h.2.2.2.2
  · right; right; right; right; right
    constructor
    · apply strictNegCone_of_determinants
      · simpa using hΔ
      · simpa using div_pos (neg_pos.mpr h.2.2.2.1) h.2.2.2.2
      · simpa using div_pos h.2.1 h.2.2.2.2
    · apply strictNegCone_of_determinants
      · simpa using hΔ
      · simpa using div_pos h.2.2.1 h.2.2.2.2
      · simpa using div_pos (neg_pos.mpr h.1) h.2.2.2.2


-- GENERAL-BEGIN
lemma planar_linear_coordinates (x y z : Fin 2 → ℝ)
    (hδ : x 0 * y 1 - x 1 * y 0 ≠ 0) :
    z = ((z 0 * y 1 - z 1 * y 0) / (x 0 * y 1 - x 1 * y 0)) • x +
      ((x 0 * z 1 - x 1 * z 0) / (x 0 * y 1 - x 1 * y 0)) • y := by
  ext i
  fin_cases i
  · change z 0 = ((z 0 * y 1 - z 1 * y 0) / (x 0 * y 1 - x 1 * y 0)) * x 0 +
      ((x 0 * z 1 - x 1 * z 0) / (x 0 * y 1 - x 1 * y 0)) * y 0
    calc
      z 0 = ((z 0 * y 1 - z 1 * y 0) * x 0 +
          (x 0 * z 1 - x 1 * z 0) * y 0) / (x 0 * y 1 - x 1 * y 0) := by
        apply (eq_div_iff hδ).mpr
        ring
      _ = _ := by ring
  · change z 1 = ((z 0 * y 1 - z 1 * y 0) / (x 0 * y 1 - x 1 * y 0)) * x 1 +
      ((x 0 * z 1 - x 1 * z 0) / (x 0 * y 1 - x 1 * y 0)) * y 1
    calc
      z 1 = ((z 0 * y 1 - z 1 * y 0) * x 1 +
          (x 0 * z 1 - x 1 * z 0) * y 1) / (x 0 * y 1 - x 1 * y 0) := by
        apply (eq_div_iff hδ).mpr
        ring
      _ = _ := by ring

lemma planar_basis_separator (x y : Fin 2 → ℝ)
    (hδ : x 0 * y 1 - x 1 * y 0 ≠ 0) (s t : ℝ) :
    ∃ u : Fin 2 → ℝ, x ⬝ᵥ u = s ∧ y ⬝ᵥ u = t := by
  refine ⟨![(s * y 1 - t * x 1) / (x 0 * y 1 - x 1 * y 0),
    (t * x 0 - s * y 0) / (x 0 * y 1 - x 1 * y 0)], ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = (x 0 * (s * y 1 - t * x 1) + x 1 * (t * x 0 - s * y 0)) /
          (x 0 * y 1 - x 1 * y 0) := by ring
      _ = s := by
        apply (div_eq_iff hδ).mpr
        ring
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = (y 0 * (s * y 1 - t * x 1) + y 1 * (t * x 0 - s * y 0)) /
          (x 0 * y 1 - x 1 * y 0) := by ring
      _ = t := by
        apply (div_eq_iff hδ).mpr
        ring

lemma StrictNegCone.map (x y z : Fin 2 → ℝ) (h : StrictNegCone x y z)
    (f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) : StrictNegCone (f x) (f y) (f z) := by
  obtain ⟨a, b, ha, hb, hz⟩ := h
  refine ⟨a, b, ha, hb, ?_⟩
  rw [hz, map_sub, map_smul, map_smul]

lemma four_vectors_negative_pair (X : Matrix (Fin 4) (Fin 2) ℝ)
    (hne : ∀ i, X i ≠ 0)
    (hlines : ∀ i j, i ≠ j → Submodule.span ℝ {X i} ≠ Submodule.span ℝ {X j})
    (hsep : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < X i ⬝ᵥ u) :
    (StrictNegCone (X 0) (X 1) (X 2) ∧ StrictNegCone (X 0) (X 1) (X 3)) ∨
    (StrictNegCone (X 0) (X 2) (X 1) ∧ StrictNegCone (X 0) (X 2) (X 3)) ∨
    (StrictNegCone (X 0) (X 3) (X 1) ∧ StrictNegCone (X 0) (X 3) (X 2)) ∨
    (StrictNegCone (X 1) (X 2) (X 0) ∧ StrictNegCone (X 1) (X 2) (X 3)) ∨
    (StrictNegCone (X 1) (X 3) (X 0) ∧ StrictNegCone (X 1) (X 3) (X 2)) ∨
    (StrictNegCone (X 2) (X 3) (X 0) ∧ StrictNegCone (X 2) (X 3) (X 1)) := by
  have hcross (i j : Fin 4) (hij : i ≠ j) : X i 0 * X j 1 - X i 1 * X j 0 ≠ 0 := by
    intro hz
    exact hlines i j hij
      (FixedPoints.Proofs.GC4.singular_metric_limit.span_eq_of_cross (X i) (X j) (hne i) (hne j) hz)
  have hδ := hcross 0 1 (by decide)
  let a := (X 2 0 * X 1 1 - X 2 1 * X 1 0) / (X 0 0 * X 1 1 - X 0 1 * X 1 0)
  let b := (X 0 0 * X 2 1 - X 0 1 * X 2 0) / (X 0 0 * X 1 1 - X 0 1 * X 1 0)
  let c := (X 3 0 * X 1 1 - X 3 1 * X 1 0) / (X 0 0 * X 1 1 - X 0 1 * X 1 0)
  let d := (X 0 0 * X 3 1 - X 0 1 * X 3 0) / (X 0 0 * X 1 1 - X 0 1 * X 1 0)
  have ha : a ≠ 0 := div_ne_zero (hcross 2 1 (by decide)) hδ
  have hb : b ≠ 0 := div_ne_zero (hcross 0 2 (by decide)) hδ
  have hc : c ≠ 0 := div_ne_zero (hcross 3 1 (by decide)) hδ
  have hd : d ≠ 0 := div_ne_zero (hcross 0 3 (by decide)) hδ
  have h2 : X 2 = a • X 0 + b • X 1 := planar_linear_coordinates (X 0) (X 1) (X 2) hδ
  have h3 : X 3 = c • X 0 + d • X 1 := planar_linear_coordinates (X 0) (X 1) (X 3) hδ
  have hΔ : a * d - b * c ≠ 0 := by
    have heq : X 2 0 * X 3 1 - X 2 1 * X 3 0 =
        (a * d - b * c) * (X 0 0 * X 1 1 - X 0 1 * X 1 0) := by
      rw [h2, h3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    intro hz
    apply hcross 2 3 (by decide)
    rw [heq, hz, zero_mul]
  have hsep' : ¬ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      0 < a * s + b * t ∧ 0 < c * s + d * t := by
    rintro ⟨s, t, hs, ht, hu, hv⟩
    obtain ⟨u, h0, h1⟩ := planar_basis_separator (X 0) (X 1) hδ s t
    apply hsep
    refine ⟨u, ?_⟩
    intro i
    fin_cases i
    · change 0 < X 0 ⬝ᵥ u
      rwa [h0]
    · change 0 < X 1 ⬝ᵥ u
      rwa [h1]
    · change 0 < X 2 ⬝ᵥ u
      rw [h2, add_dotProduct, smul_dotProduct, smul_dotProduct, h0, h1]
      exact hu
    · change 0 < X 3 ⬝ᵥ u
      rw [h3, add_dotProduct, smul_dotProduct, smul_dotProduct, h0, h1]
      exact hv
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![X 0, X 1]
  let f := B.vecMulLinear
  have hf (s t : ℝ) : f ![s, t] = s • X 0 + t • X 1 := by
    ext j
    change (∑ k : Fin 2, ![s, t] k * B k j) = s * X 0 j + t * X 1 j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, B]
  have hf0 : f ![1, 0] = X 0 := by simpa using hf 1 0
  have hf1 : f ![0, 1] = X 1 := by simpa using hf 0 1
  have hf2 : f ![a, b] = X 2 := (hf a b).trans h2.symm
  have hf3 : f ![c, d] = X 3 := (hf c d).trans h3.symm
  rcases coordinate_shared_negative_pair a b c d ha hb hc hd hΔ hsep' with
    h | h | h | h | h | h
  · left
    constructor
    · simpa only [hf0, hf1, hf2] using h.1.map _ _ _ f
    · simpa only [hf0, hf1, hf3] using h.2.map _ _ _ f
  · right; left
    constructor
    · simpa only [hf0, hf2, hf1] using h.1.map _ _ _ f
    · simpa only [hf0, hf2, hf3] using h.2.map _ _ _ f
  · right; right; left
    constructor
    · simpa only [hf0, hf3, hf1] using h.1.map _ _ _ f
    · simpa only [hf0, hf3, hf2] using h.2.map _ _ _ f
  · right; right; right; left
    constructor
    · simpa only [hf1, hf2, hf0] using h.1.map _ _ _ f
    · simpa only [hf1, hf2, hf3] using h.2.map _ _ _ f
  · right; right; right; right; left
    constructor
    · simpa only [hf1, hf3, hf0] using h.1.map _ _ _ f
    · simpa only [hf1, hf3, hf2] using h.2.map _ _ _ f
  · right; right; right; right; right
    constructor
    · simpa only [hf2, hf3, hf0] using h.1.map _ _ _ f
    · simpa only [hf2, hf3, hf1] using h.2.map _ _ _ f


-- PERMUTATION-BEGIN
lemma four_vectors_negative_permutation (X : Matrix (Fin 4) (Fin 2) ℝ)
    (hne : ∀ i, X i ≠ 0)
    (hlines : ∀ i j, i ≠ j → Submodule.span ℝ {X i} ≠ Submodule.span ℝ {X j})
    (hsep : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < X i ⬝ᵥ u) :
    ∃ (σ : Equiv.Perm (Fin 4)) (a b c d : ℝ),
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      X (σ 0) = -a • X (σ 2) - b • X (σ 3) ∧
      X (σ 1) = -c • X (σ 2) - d • X (σ 3) := by
  rcases four_vectors_negative_pair X hne hlines hsep with h | h | h | h | h | h
  · obtain ⟨a, b, ha, hb, h0⟩ := h.1
    obtain ⟨c, d, hc, hd, h1⟩ := h.2
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective
      (![2, 3, 0, 1] : Fin 4 → Fin 4) (by decide)
    refine ⟨σ, a, b, c, d, ha, hb, hc, hd, ?_, ?_⟩
    · simpa [σ] using h0
    · simpa [σ] using h1
  · obtain ⟨a, b, ha, hb, h0⟩ := h.1
    obtain ⟨c, d, hc, hd, h1⟩ := h.2
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective
      (![1, 3, 0, 2] : Fin 4 → Fin 4) (by decide)
    refine ⟨σ, a, b, c, d, ha, hb, hc, hd, ?_, ?_⟩
    · simpa [σ] using h0
    · simpa [σ] using h1
  · obtain ⟨a, b, ha, hb, h0⟩ := h.1
    obtain ⟨c, d, hc, hd, h1⟩ := h.2
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective
      (![1, 2, 0, 3] : Fin 4 → Fin 4) (by decide)
    refine ⟨σ, a, b, c, d, ha, hb, hc, hd, ?_, ?_⟩
    · simpa [σ] using h0
    · simpa [σ] using h1
  · obtain ⟨a, b, ha, hb, h0⟩ := h.1
    obtain ⟨c, d, hc, hd, h1⟩ := h.2
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective
      (![0, 3, 1, 2] : Fin 4 → Fin 4) (by decide)
    refine ⟨σ, a, b, c, d, ha, hb, hc, hd, ?_, ?_⟩
    · simpa [σ] using h0
    · simpa [σ] using h1
  · obtain ⟨a, b, ha, hb, h0⟩ := h.1
    obtain ⟨c, d, hc, hd, h1⟩ := h.2
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective
      (![0, 2, 1, 3] : Fin 4 → Fin 4) (by decide)
    refine ⟨σ, a, b, c, d, ha, hb, hc, hd, ?_, ?_⟩
    · simpa [σ] using h0
    · simpa [σ] using h1
  · obtain ⟨a, b, ha, hb, h0⟩ := h.1
    obtain ⟨c, d, hc, hd, h1⟩ := h.2
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective
      (![0, 1, 2, 3] : Fin 4 → Fin 4) (by decide)
    refine ⟨σ, a, b, c, d, ha, hb, hc, hd, ?_, ?_⟩
    · simpa [σ] using h0
    · simpa [σ] using h1

lemma four_vectors_ordered_negative_pair (X : Matrix (Fin 4) (Fin 2) ℝ)
    (hne : ∀ i, X i ≠ 0)
    (hlines : ∀ i j, i ≠ j → Submodule.span ℝ {X i} ≠ Submodule.span ℝ {X j})
    (hsep : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < X i ⬝ᵥ u) :
    ∃ (σ : Equiv.Perm (Fin 4)) (a b c d : ℝ),
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a * d < b * c ∧
      (X (σ 2) 0 * X (σ 3) 1 - X (σ 2) 1 * X (σ 3) 0 ≠ 0) ∧
      X (σ 0) = -a • X (σ 2) - b • X (σ 3) ∧
      X (σ 1) = -c • X (σ 2) - d • X (σ 3) := by
  have hcross (i j : Fin 4) (hij : i ≠ j) : X i 0 * X j 1 - X i 1 * X j 0 ≠ 0 := by
    intro hz
    exact hlines i j hij
      (FixedPoints.Proofs.GC4.singular_metric_limit.span_eq_of_cross (X i) (X j) (hne i) (hne j) hz)
  obtain ⟨σ, a, b, c, d, ha, hb, hc, hd, h0, h1⟩ :=
    four_vectors_negative_permutation X hne hlines hsep
  have hcoeff : a * d ≠ b * c := by
    have heq : X (σ 0) 0 * X (σ 1) 1 - X (σ 0) 1 * X (σ 1) 0 =
        (a * d - b * c) * (X (σ 2) 0 * X (σ 3) 1 - X (σ 2) 1 * X (σ 3) 0) := by
      rw [h0, h1]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    intro hz
    apply hcross (σ 0) (σ 1) (σ.injective.ne (by decide))
    rw [heq, hz, sub_self, zero_mul]
  rcases lt_or_gt_of_ne hcoeff with hlt | hgt
  · exact ⟨σ, a, b, c, d, ha, hb, hc, hd, hlt,
      hcross (σ 2) (σ 3) (σ.injective.ne (by decide)), h0, h1⟩
  · let τ : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans σ
    refine ⟨τ, b, a, d, c, hb, ha, hd, hc, hgt,
      hcross (τ 2) (τ 3) (τ.injective.ne (by decide)), ?_, ?_⟩
    · change X (σ 0) = -b • X (σ 3) - a • X (σ 2)
      rw [h0]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · change X (σ 1) = -d • X (σ 3) - c • X (σ 2)
      rw [h1]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring


lemma canonical_rows_ne_zero (p : ℝ) (i : Fin 4) : FourLines.canonicalRows p i ≠ 0 := by
  intro hz
  have h := congrFun hz 1
  fin_cases i <;> norm_num [FourLines.canonicalRows] at h

lemma canonical_rows_rank (p : ℝ) : (FourLines.canonicalRows p).rank = 2 := by
  let e : Fin 2 → Fin 4 := ![2,3]
  have heq : (FourLines.canonicalRows p).submatrix e id =
      (!![-1,1;-1,-1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [FourLines.canonicalRows,e,Matrix.submatrix_apply]
  have hl := (FourLines.canonicalRows p).rank_submatrix_le e id
  have hr : ((FourLines.canonicalRows p).submatrix e id).rank = 2 := by
    apply Matrix.rank_of_det_ne_zero
    rw [heq]
    norm_num [Matrix.det_fin_two]
  have hu := Matrix.rank_le_card_width (FourLines.canonicalRows p)
  simp only [Fintype.card_fin] at hu
  omega

noncomputable def canonicalUnit (p : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  rownorm (FourLines.canonicalRows p)

lemma fourRows_planar_metric (z p d : ℝ) (hd : 0 < d) :
    IsPlanarMetric (canonicalUnit p)
      (FourLines.fourRows z p d * (FourLines.fourRows z p d)ᵀ) (FourLines.metric z d) := by
  have hunit := rownorm_rows_unit (FourLines.canonicalRows p) (canonical_rows_ne_zero p)
  have hr : (canonicalUnit p).rank = 2 := by
    rw [canonicalUnit, rownorm_rank _ (canonical_rows_ne_zero p), canonical_rows_rank]
  have hB : (FourLines.triangular d z 1).det ≠ 0 := by
    simp [FourLines.triangular, Matrix.det_fin_two, hd.ne']
  have hh := rownorm_metric (canonicalUnit p) hr hunit (FourLines.triangular d z 1) hB
  have hnorm : rownorm (canonicalUnit p * FourLines.triangular d z 1) = FourLines.fourRows z p d := by
    rw [canonicalUnit, rownorm_mul_rownorm _ (canonical_rows_ne_zero p), FourLines.canonical_rownorm]
  rw [hnorm, FourLines.canonical_transform_covariance z d hd.ne'] at hh
  have hscaled := planar_metric_smul _ _ _ hh d⁻¹ (inv_pos.mpr hd)
  simpa only [smul_smul, inv_mul_cancel₀ hd.ne', one_smul] using hscaled

lemma fourRows_positive_skew_converges
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank = 2) (z₀ p d₀ : ℝ)
    (hp : 1 < p) (hz₀ : 0 < z₀) (hd₀ : 0 < d₀)
    (hinit : AreGramVectors (R 0) (FourLines.fourRows z₀ p d₀)) :
    ∃ L ∈ FixedPointSet 4, Tendsto R atTop (nhds L) := by
  let step : ℝ × ℝ → ℝ × ℝ := fun v =>
    let S := gramScatter (FourLines.fourRows v.1 p v.2)
    ((S 0 0*v.1 + S 0 1)/Real.sqrt S.det, S 0 0*v.2/Real.sqrt S.det)
  let v : ℕ → ℝ × ℝ := fun n => (step^[n]) (z₀,d₀)
  have hv0 : v 0 = (z₀,d₀) := rfl
  have hvstep : ∀ n, v (n+1) = step (v n) := fun n => Function.iterate_succ_apply' _ _ _
  let z : ℕ → ℝ := fun n => (v n).1
  let d : ℕ → ℝ := fun n => (v n).2
  have hzstep (n : ℕ) : z (n+1) =
      (gramScatter (FourLines.fourRows (z n) p (d n)) 0 0*z n +
       gramScatter (FourLines.fourRows (z n) p (d n)) 0 1) /
       Real.sqrt (gramScatter (FourLines.fourRows (z n) p (d n))).det := by
    change (v (n+1)).1 = _
    rw [hvstep]
  have hdstep (n : ℕ) : d (n+1) =
      gramScatter (FourLines.fourRows (z n) p (d n)) 0 0*d n /
       Real.sqrt (gramScatter (FourLines.fourRows (z n) p (d n))).det := by
    change (v (n+1)).2 = _
    rw [hvstep]
  have hinv : ∀ n, 0 < d n ∧ AreGramVectors (R n) (FourLines.fourRows (z n) p (d n)) := by
    intro n
    induction n with
    | zero => exact ⟨hd₀,hinit⟩
    | succ n ih =>
      have hpos := scatter_posDef_of_next_rank_two (R n) _ ih.2 (by rw [← hR.2]; exact hr (n+1))
      constructor
      · rw [hdstep]
        exact div_pos (mul_pos hpos.diag_pos ih.1) (Real.sqrt_pos.mpr hpos.det_pos)
      · rw [hR.2, hzstep, hdstep]
        exact FourLines.fourRows_pearson_update (R n) (hR.1 n) (z n) p (d n) ih.2 hpos.det_pos
  have hdet (n : ℕ) : 0 < (gramScatter (FourLines.fourRows (z n) p (d n))).det :=
    (scatter_posDef_of_next_rank_two (R n) _ (hinv n).2 (by rw [← hR.2]; exact hr (n+1))).det_pos
  have hlim := FourLines.fourRows_metric_det_tendsto_zero_initial p z d hp hz₀
    (fun n => (hinv n).1) hdet hzstep
  apply convergence_of_singular_metrics R hR hr (canonicalUnit p)
    (fun n => FourLines.normalizedMetric (z n) (d n))
  · intro n
    have hh := fourRows_planar_metric (z n) p (d n) (hinv n).1
    rw [← (hinv n).2.1] at hh
    exact (planar_metric_normalize_trace _ _ _ hh).1
  · intro n
    exact (planar_metric_normalize_trace _ _ _
      (fourRows_planar_metric (z n) p (d n) (hinv n).1)).2
  · exact hlim


-- OPPOSITE-NEW-BEGIN
lemma cotangent_difference_sq_bound (x y z t : ℝ)
    (hv : x^2+y^2=1) (hw : z^2+t^2=1) (hsmall : x^2+z^2 ≤ 1/2) :
    (x/y-z/t)^2 ≤ 4*(x^2+z^2) := by
  have hy : 0 < y^2 := by nlinarith [sq_nonneg z]
  have ht : 0 < t^2 := by nlinarith [sq_nonneg x]
  have hxy : (x/y)^2 ≤ 2*x^2 := by
    rw [div_pow]
    apply (div_le_iff₀ hy).2
    have hyhalf : 1/2 ≤ y^2 := by nlinarith [sq_nonneg z]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hyhalf)]
  have hzt : (z/t)^2 ≤ 2*z^2 := by
    rw [div_pow]
    apply (div_le_iff₀ ht).2
    have hthalf : 1/2 ≤ t^2 := by nlinarith [sq_nonneg x]
    nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.2 hthalf)]
  nlinarith [sq_nonneg (x/y+z/t)]

lemma cotangent_difference_coordinate_lower (x y z t : ℝ)
    (hv : x^2+y^2=1) (hw : z^2+t^2=1) :
    min ((x/y-z/t)^2/4) (1/2) ≤ x^2+z^2 := by
  by_cases hs : x^2+z^2 ≤ 1/2
  · have h := cotangent_difference_sq_bound x y z t hv hw hs
    exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma positive_geometric_growth_tendsto (F : ℕ → ℝ) (k : ℝ)
    (hF : 0 < F 0) (hk : 1 < k) (hstep : ∀ n, k*F n ≤ F (n+1)) :
    Tendsto F atTop atTop := by
  have hbound : ∀ n, F 0*k^n ≤ F n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        F 0*k^(n+1) = k*(F 0*k^n) := by ring
        _ ≤ k*F n := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ F (n+1) := hstep n
  exact tendsto_atTop_mono hbound
    (Tendsto.const_mul_atTop hF (tendsto_pow_atTop_atTop_of_one_lt hk))

lemma opposite_pair_cotangent_sq_tendsto_atTop
    (x y z t a b C : ℕ → ℝ)
    (hv : ∀ n, (x n)^2+(y n)^2=1) (hw : ∀ n, (z n)^2+(t n)^2=1)
    (ha : ∀ n, a n = 2+((x n)^2+(z n)^2)/2+(x n-z n)^2/4)
    (hC : ∀ n, C n ≤ 2) (hdet : ∀ n, 0 < a n*C n-(b n)^2)
    (hinit : 0 < (x 0/y 0-z 0/t 0)^2)
    (hnext : ∀ n, (x (n+1)/y (n+1)-z (n+1)/t (n+1))^2 =
      (a n/Real.sqrt (a n*C n-(b n)^2))^2*(x n/y n-z n/t n)^2) :
    Tendsto (fun n => (x n/y n-z n/t n)^2) atTop atTop := by
  let F : ℕ → ℝ := fun n => (x n/y n-z n/t n)^2
  have hapos : ∀ n, 2 ≤ a n := by
    intro n
    rw [ha n]
    nlinarith [sq_nonneg (x n), sq_nonneg (z n), sq_nonneg (x n-z n)]
  have hmult : ∀ n, 1 ≤ (a n/Real.sqrt (a n*C n-(b n)^2))^2 := by
    intro n
    have hl := opposite_pair_multiplier_sq_lower (a n) (b n) (C n)
      (by linarith [hapos n]) (hC n) (hdet n)
    linarith [hapos n]
  have hmono : Monotone F := monotone_nat_of_le_succ (fun n => by
    dsimp [F]
    rw [hnext]
    nlinarith [sq_nonneg (x n/y n-z n/t n), hmult n])
  let ε : ℝ := min (F 0/4) (1/2)
  have hepos : 0 < ε := lt_min (by dsimp [F]; linarith) (by norm_num)
  have hecoord : ∀ n, ε ≤ (x n)^2+(z n)^2 := by
    intro n
    have hm : F 0 ≤ F n := hmono (Nat.zero_le n)
    have hmin : ε ≤ min (F n/4) (1/2) :=
      min_le_min_right (1/2) (by linarith)
    exact hmin.trans (cotangent_difference_coordinate_lower _ _ _ _ (hv n) (hw n))
  apply positive_geometric_growth_tendsto F (1+ε/4) hinit (by linarith)
  intro n
  have hl := opposite_pair_multiplier_sq_lower (a n) (b n) (C n)
    (by linarith [hapos n]) (hC n) (hdet n)
  have hm : 1+ε/4 ≤ (a n/Real.sqrt (a n*C n-(b n)^2))^2 := by
    have han := ha n
    have he := hecoord n
    nlinarith [sq_nonneg (x n-z n)]
  dsimp [F]
  rw [hnext]
  exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)


lemma triangular_factor_covariance (a b C : ℝ) (hd : 0 ≤ a*C-b^2) :
    !![a, 0; b, Real.sqrt (a*C-b^2)] * (!![a, 0; b, Real.sqrt (a*C-b^2)])ᵀ =
      a • !![a, b; b, C] := by
  have hs := Real.sq_sqrt hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith [hs]

lemma triangular_ordinate_ne_zero {m : ℕ} (X : Matrix (Fin m) (Fin 2) ℝ)
    (i : Fin m) (a b d : ℝ) (hd : 0 < d) (hy : X i 1 ≠ 0) :
    rownorm (X * !![a, 0; b, Real.sqrt d]) i 1 ≠ 0 := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hrow : 0 < ∑ k, (X * !![a, 0; b, Real.sqrt d]) i k ^ 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_succ]
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero hy hs), sq_nonneg (X i 0*a+X i 1*b)]
  apply div_ne_zero
  · simpa [Matrix.mul_apply, Fin.sum_univ_succ] using mul_ne_zero hy hs
  · exact (Real.sqrt_pos.2 hrow).ne'

lemma opposite_pair_step_shape (x y z t a b d : ℝ) (ha : 0 < a) :
    let Y := rownorm (oppositePairRows x y z t * !![a, 0; b, Real.sqrt d])
    Y = oppositePairRows (Y 2 0) (Y 2 1) (Y 3 0) (Y 3 1) := by
  dsimp only
  have hs : Real.sqrt (a^2)=a := Real.sqrt_sq ha.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oppositePairRows, rownorm, Matrix.mul_apply, Fin.sum_univ_succ, hs, ha.ne']

noncomputable def oppositeStateRows (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  oppositePairRows (v 0) (v 1) (v 2) (v 3)

noncomputable def oppositeStateFactor (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let S := gramScatter (oppositeStateRows v)
  !![S 0 0, 0; S 0 1, Real.sqrt (S 0 0*S 1 1-(S 0 1)^2)]

noncomputable def oppositeStateStep (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let Y := rownorm (oppositeStateRows v * oppositeStateFactor v)
  ![Y 2 0, Y 2 1, Y 3 0, Y 3 1]

lemma opposite_state_step_rows (v : Fin 4 → ℝ)
    (hv : (v 0)^2+(v 1)^2=1) (hw : (v 2)^2+(v 3)^2=1) :
    oppositeStateRows (oppositeStateStep v) =
      rownorm (oppositeStateRows v * oppositeStateFactor v) := by
  have ha := (opposite_pair_scatter_bounds (v 0) (v 1) (v 2) (v 3) hv hw).1
  symm
  exact opposite_pair_step_shape _ _ _ _ _ _ _ (by dsimp [oppositeStateRows]; linarith)

lemma opposite_state_step_gram (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : NaturalDomain R) (v : Fin 4 → ℝ) (hY : AreGramVectors R (oppositeStateRows v))
    (hr : (pearson R).rank=2) :
    AreGramVectors (pearson R) (oppositeStateRows (oppositeStateStep v)) := by
  have hv : (v 0)^2+(v 1)^2=1 := by
    simpa [oppositeStateRows, oppositePairRows, Fin.sum_univ_succ] using hY.2 2
  have hw : (v 2)^2+(v 3)^2=1 := by
    simpa [oppositeStateRows, oppositePairRows, Fin.sum_univ_succ] using hY.2 3
  rw [opposite_state_step_rows v hv hw]
  let S := gramScatter (oppositeStateRows v)
  have ha : 0 < S 0 0 := by
    have h := (opposite_pair_scatter_bounds (v 0) (v 1) (v 2) (v 3) hv hw).1
    dsimp [S, oppositeStateRows]
    linarith
  have hS : S = !![S 0 0, S 0 1; S 0 1, S 1 1] := by
    dsimp [S, oppositeStateRows]
    rw [opposite_pair_scatter]
    rfl
  have hd : 0 < S 0 0*S 1 1-(S 0 1)^2 := by
    have h := (scatter_posDef_of_next_rank_two R _ hY hr).det_pos
    change 0 < S.det at h
    rw [hS] at h
    simpa [Matrix.det_fin_two, pow_two] using h
  apply rownorm_update_of_scaled_scatter R hR _ hY _ (S 0 0) ha
  change oppositeStateFactor v * (oppositeStateFactor v)ᵀ = S 0 0 • S
  conv_rhs => rw [hS]
  exact triangular_factor_covariance _ _ _ hd.le


noncomputable def oppositeCotSq (v : Fin 4 → ℝ) : ℝ :=
  (v 0/v 1-v 2/v 3)^2

lemma opposite_state_det_pos (R : Matrix (Fin 4) (Fin 4) ℝ)
    (v : Fin 4 → ℝ) (hY : AreGramVectors R (oppositeStateRows v))
    (hr : (pearson R).rank=2) :
    let S := gramScatter (oppositeStateRows v)
    0 < S 0 0*S 1 1-(S 0 1)^2 := by
  have h := (scatter_posDef_of_next_rank_two R _ hY hr).det_pos
  simpa [oppositeStateRows, opposite_pair_scatter, Matrix.det_fin_two, pow_two] using h

lemma opposite_state_step_ordinate (v : Fin 4 → ℝ)
    (hd : let S := gramScatter (oppositeStateRows v); 0 < S 0 0*S 1 1-(S 0 1)^2)
    (hy : v 1 ≠ 0) (ht : v 3 ≠ 0) :
    oppositeStateStep v 1 ≠ 0 ∧ oppositeStateStep v 3 ≠ 0 := by
  constructor
  · exact triangular_ordinate_ne_zero (oppositeStateRows v) 2 _ _ _ hd hy
  · exact triangular_ordinate_ne_zero (oppositeStateRows v) 3 _ _ _ hd ht

lemma opposite_state_step_cotangent_sq (v : Fin 4 → ℝ)
    (hd : let S := gramScatter (oppositeStateRows v); 0 < S 0 0*S 1 1-(S 0 1)^2)
    (hy : v 1 ≠ 0) (ht : v 3 ≠ 0) :
    let S := gramScatter (oppositeStateRows v)
    oppositeCotSq (oppositeStateStep v) =
      (S 0 0/Real.sqrt (S 0 0*S 1 1-(S 0 1)^2))^2 * oppositeCotSq v := by
  let S := gramScatter (oppositeStateRows v)
  have hu := triangular_cotangent_update (oppositeStateRows v) 2
    (S 0 0) (S 0 1) (S 0 0*S 1 1-(S 0 1)^2) hd hy
  have hw := triangular_cotangent_update (oppositeStateRows v) 3
    (S 0 0) (S 0 1) (S 0 0*S 1 1-(S 0 1)^2) hd ht
  change ((rownorm (oppositeStateRows v * oppositeStateFactor v) 2 0 /
      rownorm (oppositeStateRows v * oppositeStateFactor v) 2 1 -
      rownorm (oppositeStateRows v * oppositeStateFactor v) 3 0 /
      rownorm (oppositeStateRows v * oppositeStateFactor v) 3 1))^2 = _
  dsimp only [oppositeStateFactor]
  dsimp only [S] at hu hw
  rw [hu, hw]
  simp only [oppositeStateRows, oppositePairRows, oppositeCotSq]
  change (((S 0 0*(v 0/v 1)+S 0 1)/Real.sqrt (S 0 0*S 1 1-(S 0 1)^2) -
    (S 0 0*(v 2/v 3)+S 0 1)/Real.sqrt (S 0 0*S 1 1-(S 0 1)^2)))^2 =
      (S 0 0/Real.sqrt (S 0 0*S 1 1-(S 0 1)^2))^2*(v 0/v 1-v 2/v 3)^2
  ring

lemma opposite_orbit_cotangent_diverges
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank=2) (v₀ : Fin 4 → ℝ)
    (hY₀ : AreGramVectors (R 0) (oppositeStateRows v₀))
    (hy₀ : v₀ 1 ≠ 0) (ht₀ : v₀ 3 ≠ 0) (hD₀ : 0 < oppositeCotSq v₀) :
    ∃ v : ℕ → Fin 4 → ℝ, v 0=v₀ ∧
      (∀ n, AreGramVectors (R n) (oppositeStateRows (v n))) ∧
      (∀ n, v n 1 ≠ 0 ∧ v n 3 ≠ 0) ∧
      Tendsto (fun n => oppositeCotSq (v n)) atTop atTop := by
  let v : ℕ → Fin 4 → ℝ := fun n => (oppositeStateStep^[n]) v₀
  have hv₀ : v 0=v₀ := rfl
  have hvnext : ∀ n, v (n+1)=oppositeStateStep (v n) := by
    intro n
    exact Function.iterate_succ_apply' _ _ _
  have hY : ∀ n, AreGramVectors (R n) (oppositeStateRows (v n)) := by
    intro n
    induction n with
    | zero => exact hY₀
    | succ n ih =>
      rw [hR.2, hvnext]
      exact opposite_state_step_gram _ (hR.1 n) _ ih (by rw [← hR.2]; exact hr _)
  have hdet (n : ℕ) : let S := gramScatter (oppositeStateRows (v n));
      0 < S 0 0*S 1 1-(S 0 1)^2 :=
    opposite_state_det_pos _ _ (hY n) (by rw [← hR.2]; exact hr _)
  have hnonzero : ∀ n, v n 1 ≠ 0 ∧ v n 3 ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨hy₀, ht₀⟩
    | succ n ih => rw [hvnext]; exact opposite_state_step_ordinate _ (hdet n) ih.1 ih.2
  refine ⟨v, hv₀, hY, hnonzero, ?_⟩
  have hvunit (n : ℕ) : (v n 0)^2+(v n 1)^2=1 := by
    simpa [oppositeStateRows, oppositePairRows, Fin.sum_univ_succ] using (hY n).2 2
  have hwunit (n : ℕ) : (v n 2)^2+(v n 3)^2=1 := by
    simpa [oppositeStateRows, oppositePairRows, Fin.sum_univ_succ] using (hY n).2 3
  apply opposite_pair_cotangent_sq_tendsto_atTop
    (fun n => v n 0) (fun n => v n 1) (fun n => v n 2) (fun n => v n 3)
    (fun n => gramScatter (oppositeStateRows (v n)) 0 0)
    (fun n => gramScatter (oppositeStateRows (v n)) 0 1)
    (fun n => gramScatter (oppositeStateRows (v n)) 1 1)
    hvunit hwunit
  · intro n
    simp [oppositeStateRows, opposite_pair_scatter]
  · intro n
    exact (opposite_pair_scatter_bounds _ _ _ _ (hvunit n) (hwunit n)).2
  · exact hdet
  · exact hD₀
  · intro n
    have h := opposite_state_step_cotangent_sq (v n) (hdet n) (hnonzero n).1 (hnonzero n).2
    simpa only [← hvnext, oppositeCotSq] using h

lemma cotangent_sq_gram_formula (x y z t : ℝ)
    (hv : x^2+y^2=1) (hw : z^2+t^2=1) (hy : y ≠ 0) (ht : t ≠ 0) :
    (x/y-z/t)^2 = (1-(x*z+y*t)^2)/((1-x^2)*(1-z^2)) := by
  have hxy : 1-x^2=y^2 := by linarith
  have hzt : 1-z^2=t^2 := by linarith
  have hid : (x*t-z*y)^2+(x*z+y*t)^2=1 := by
    calc
      _ = (x^2+y^2)*(z^2+t^2) := by ring
      _ = 1 := by rw [hv, hw]; norm_num
  rw [hxy, hzt]
  field_simp [hy, ht]
  nlinarith [hid]

lemma opposite_cotangent_gram_invariant (R : Matrix (Fin 4) (Fin 4) ℝ)
    (v : Fin 4 → ℝ) (hY : AreGramVectors R (oppositeStateRows v))
    (hy : v 1 ≠ 0) (ht : v 3 ≠ 0) :
    oppositeCotSq v = (1-(R 2 3)^2)/((1-(R 0 2)^2)*(1-(R 0 3)^2)) := by
  have hv : (v 0)^2+(v 1)^2=1 := by
    simpa [oppositeStateRows, oppositePairRows, Fin.sum_univ_succ] using hY.2 2
  have hw : (v 2)^2+(v 3)^2=1 := by
    simpa [oppositeStateRows, oppositePairRows, Fin.sum_univ_succ] using hY.2 3
  rw [hY.1]
  simpa [oppositeStateRows, oppositePairRows, Matrix.mul_apply, Fin.sum_univ_succ,
    oppositeCotSq] using cotangent_sq_gram_formula _ _ _ _ hv hw hy ht

lemma opposite_orbit_gram_invariant_diverges
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank=2) (v₀ : Fin 4 → ℝ)
    (hY₀ : AreGramVectors (R 0) (oppositeStateRows v₀))
    (hy₀ : v₀ 1 ≠ 0) (ht₀ : v₀ 3 ≠ 0) (hD₀ : 0 < oppositeCotSq v₀) :
    Tendsto (fun n => (1-(R n 2 3)^2)/((1-(R n 0 2)^2)*(1-(R n 0 3)^2))) atTop atTop := by
  obtain ⟨v, _, hY, hn, hlim⟩ := opposite_orbit_cotangent_diverges R hR hr v₀ hY₀ hy₀ ht₀ hD₀
  have heq : (fun n => oppositeCotSq (v n)) =
      (fun n => (1-(R n 2 3)^2)/((1-(R n 0 2)^2)*(1-(R n 0 3)^2))) := by
    funext n
    exact opposite_cotangent_gram_invariant _ _ (hY n) (hn n).1 (hn n).2
  rwa [← heq]


lemma opposite_invariant_cluster_collapse
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hdiv : Tendsto (fun n => (1-(R n 2 3)^2)/((1-(R n 0 2)^2)*(1-(R n 0 3)^2))) atTop atTop)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L ∈ clusterSet R) :
    (L 0 2)^2=1 ∨ (L 0 3)^2=1 := by
  have hc : MapClusterPt L atTop R :=
    mapClusterPt_atTop_iff_forall_mem_closure.2 (Set.mem_iInter.mp hL)
  letI : FirstCountableTopology (Matrix (Fin 4) (Fin 4) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 4 → ℝ))
  obtain ⟨φ, hφ, hlim⟩ := hc.tendsto_subseq
  have hzero : (1-(L 0 2)^2)*(1-(L 0 3)^2)=0 := by
    by_contra hn
    have hcont : ContinuousAt (fun M : Matrix (Fin 4) (Fin 4) ℝ =>
        (1-(M 2 3)^2)/((1-(M 0 2)^2)*(1-(M 0 3)^2))) L := by
      fun_prop (disch := exact hn)
    have hfin := hcont.tendsto.comp hlim
    have hinf := hdiv.comp hφ.tendsto_atTop
    exact not_tendsto_nhds_of_tendsto_atTop hinf _ hfin
  rcases mul_eq_zero.mp hzero with h | h
  · left; linarith
  · right; linarith

lemma cluster_entry_eq_of_all
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L ∈ clusterSet R) (i j : Fin 4) (c : ℝ) (heq : ∀ n, R n i j=c) :
    L i j=c := by
  have hc : MapClusterPt L atTop R :=
    mapClusterPt_atTop_iff_forall_mem_closure.2 (Set.mem_iInter.mp hL)
  letI : FirstCountableTopology (Matrix (Fin 4) (Fin 4) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 4 → ℝ))
  obtain ⟨φ, _, hlim⟩ := hc.tendsto_subseq
  have hcoord : Tendsto (fun n => R (φ n) i j) atTop (nhds (L i j)) :=
    ((continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hlim))
  simp only [heq] at hcoord
  exact tendsto_nhds_unique hcoord tendsto_const_nhds

lemma opposite_collapsed_two_lines (L : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin 2) ℝ) (hY : AreGramVectors L Y)
    (h01 : (L 0 1)^2=1) (hc : (L 0 2)^2=1 ∨ (L 0 3)^2=1) :
    ∃ ℓ₁ ℓ₂ : Submodule ℝ (Fin 2 → ℝ),
      IsPlanarLine ℓ₁ ∧ IsPlanarLine ℓ₂ ∧ ∀ i, Y i ∈ ℓ₁ ∨ Y i ∈ ℓ₂ := by
  have hsym (i j : Fin 4) : L i j=L j i := by
    rw [hY.1]
    exact dotProduct_comm _ _
  have hne (i : Fin 4) : Y i ≠ 0 := by
    intro hz
    have hu := hY.2 i
    simp [hz] at hu
  have h1 : Y 1 ∈ Submodule.span ℝ {Y 0} :=
    gram_line_of_corr_square L Y hY 1 0 (by rwa [hsym])
  rcases hc with h2 | h3
  · refine ⟨Submodule.span ℝ {Y 0}, Submodule.span ℝ {Y 3},
      finrank_span_singleton (hne 0), finrank_span_singleton (hne 3), ?_⟩
    intro i
    fin_cases i
    · left; exact Submodule.subset_span (by simp)
    · exact Or.inl h1
    · left; exact gram_line_of_corr_square L Y hY 2 0 (by rwa [hsym])
    · right; exact Submodule.subset_span (by simp)
  · refine ⟨Submodule.span ℝ {Y 0}, Submodule.span ℝ {Y 2},
      finrank_span_singleton (hne 0), finrank_span_singleton (hne 2), ?_⟩
    intro i
    fin_cases i
    · left; exact Submodule.subset_span (by simp)
    · exact Or.inl h1
    · right; exact Submodule.subset_span (by simp)
    · left; exact gram_line_of_corr_square L Y hY 3 0 (by rwa [hsym])

lemma convergence_of_opposite_pair_initial
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank=2) (v₀ : Fin 4 → ℝ)
    (hY₀ : AreGramVectors (R 0) (oppositeStateRows v₀))
    (hy₀ : v₀ 1 ≠ 0) (ht₀ : v₀ 3 ≠ 0) (hD₀ : 0 < oppositeCotSq v₀) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  obtain ⟨v, _, hY, hn, hlim⟩ := opposite_orbit_cotangent_diverges R hR hr v₀ hY₀ hy₀ ht₀ hD₀
  have hdiv := opposite_orbit_gram_invariant_diverges R hR hr v₀ hY₀ hy₀ ht₀ hD₀
  have hp : ∀ n, R n 0 1=-1 := by
    intro n
    rw [(hY n).1]
    simp [oppositeStateRows, oppositePairRows, Matrix.mul_apply, Fin.sum_univ_succ]
  apply FixedPoints.GC4.boundary_principle R hR hr
  intro L hL
  obtain ⟨Y, hY⟩ := cluster_planar R hR (fun n => (hr n).le) L hL
  have h01 : (L 0 1)^2=1 := by
    rw [cluster_entry_eq_of_all R L hL 0 1 (-1) hp]
    norm_num
  obtain ⟨ℓ₁, ℓ₂, h₁, h₂, hall⟩ := opposite_collapsed_two_lines L Y hY h01
    (opposite_invariant_cluster_collapse R hdiv L hL)
  exact ⟨Y, ℓ₁, ℓ₂, hY, h₁, h₂, hall⟩


def planarCross (u v : Fin 2 → ℝ) : ℝ := u 0*v 1-u 1*v 0

lemma opposite_pair_canonical_coordinates
    (R : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : AreGramVectors R Y) (hop : Y 1 = -Y 0)
    (h02 : planarCross (Y 0) (Y 2) ≠ 0) (h03 : planarCross (Y 0) (Y 3) ≠ 0)
    (h23 : planarCross (Y 2) (Y 3) ≠ 0) :
    ∃ v : Fin 4 → ℝ, AreGramVectors R (oppositeStateRows v) ∧
      v 1 ≠ 0 ∧ v 3 ≠ 0 ∧ 0 < oppositeCotSq v := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![Y 0 0, -Y 0 1; Y 0 1, Y 0 0]
  let A := Y*Q
  have hu : (Y 0 0)^2+(Y 0 1)^2=1 := by
    simpa [Fin.sum_univ_succ] using hY.2 0
  have hQ : Q*Qᵀ=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> nlinarith [hu]
  have hAG : A*Aᵀ=R := by
    dsimp only [A]
    calc
      (Y*Q)*(Y*Q)ᵀ = Y*(Q*Qᵀ)*Yᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R := by rw [hQ]; simpa using hY.1.symm
  have hA : AreGramVectors R A := by
    refine ⟨hAG.symm, ?_⟩
    intro i
    have hi := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i) hAG
    have hdiag : R i i=1 := by
      rw [hY.1]
      simpa [Matrix.mul_apply, pow_two] using hY.2 i
    rw [hdiag] at hi
    simpa [Matrix.mul_apply, pow_two] using hi
  have hA0 : A 0 = ![1,0] := by
    ext j
    fin_cases j <;> simp [A, Q, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith [hu]
  have hop0 : Y 1 0 = -Y 0 0 := congrFun hop 0
  have hop1 : Y 1 1 = -Y 0 1 := congrFun hop 1
  have hA1 : A 1 = ![-1,0] := by
    ext j
    fin_cases j <;> simp [A, Q, Matrix.mul_apply, Fin.sum_univ_succ, hop0, hop1] <;> nlinarith [hu]
  let v : Fin 4 → ℝ := ![A 2 0, A 2 1, A 3 0, A 3 1]
  have hshape : oppositeStateRows v=A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oppositeStateRows, oppositePairRows, v, hA0, hA1]
  have hy : v 1=planarCross (Y 0) (Y 2) := by
    simp [v, A, Q, Matrix.mul_apply, Fin.sum_univ_succ, planarCross]
    ring
  have ht : v 3=planarCross (Y 0) (Y 3) := by
    simp [v, A, Q, Matrix.mul_apply, Fin.sum_univ_succ, planarCross]
    ring
  have hyne : v 1 ≠ 0 := by rwa [hy]
  have htne : v 3 ≠ 0 := by rwa [ht]
  have hc : v 0*v 3-v 2*v 1=planarCross (Y 2) (Y 3) := by
    simp [v, A, Q, Matrix.mul_apply, Fin.sum_univ_succ, planarCross]
    linear_combination (Y 2 0*Y 3 1-Y 2 1*Y 3 0)*hu
  refine ⟨v, hshape.symm ▸ hA, hyne, htne, ?_⟩
  apply sq_pos_of_ne_zero
  intro hz
  have hm := (div_eq_div_iff hyne htne).1 (sub_eq_zero.mp hz)
  apply h23
  rw [← hc]
  exact sub_eq_zero.mpr hm

lemma convergence_of_three_line_opposite_initial
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank=2) (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : AreGramVectors (R 0) Y) (hop : Y 1 = -Y 0)
    (h02 : planarCross (Y 0) (Y 2) ≠ 0) (h03 : planarCross (Y 0) (Y 3) ≠ 0)
    (h23 : planarCross (Y 2) (Y 3) ≠ 0) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  obtain ⟨v, hv, hy, ht, hD⟩ := opposite_pair_canonical_coordinates (R 0) Y hY hop h02 h03 h23
  exact convergence_of_opposite_pair_initial R hR hr v hv hy ht hD


def pairedSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

lemma fourRows_neg_skew (z p d : ℝ) :
    FourLines.fourRows (-z) p d =
      (FourLines.fourRows z p d).submatrix pairedSwap id * (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h1 : -z+p*d = -(z-p*d) := by ring
  have h2 : -z-p*d = -(z+p*d) := by ring
  have h3 : -z-d = -(z+d) := by ring
  have h4 : -z+d = -(z-d) := by ring
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [FourLines.fourRows, FourLines.circleRow, pairedSwap, Equiv.swap_apply_def,
      h1,h2,h3,h4] <;> ring

lemma fourRows_neg_skew_gram (z p d : ℝ) :
    FourLines.fourRows (-z) p d * (FourLines.fourRows (-z) p d)ᵀ =
      (FourLines.fourRows z p d * (FourLines.fourRows z p d)ᵀ).submatrix pairedSwap pairedSwap := by
  have hO : (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [fourRows_neg_skew]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ), hO, Matrix.one_mul]
  ext i j
  rfl

lemma fourRows_negative_skew_converges
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank = 2) (z₀ p d₀ : ℝ)
    (hp : 1 < p) (hz₀ : z₀ < 0) (hd₀ : 0 < d₀)
    (hinit : AreGramVectors (R 0) (FourLines.fourRows z₀ p d₀)) :
    ∃ L ∈ FixedPointSet 4, Tendsto R atTop (nhds L) := by
  have hr' : ∀ n, ((R n).submatrix pairedSwap pairedSwap).rank = 2 := by
    intro n
    rw [Matrix.rank_submatrix, hr]
  have hinit' : AreGramVectors ((R 0).submatrix pairedSwap pairedSwap)
      (FourLines.fourRows (-z₀) p d₀) := by
    refine ⟨?_, FourLines.fourRows_unit _ _ _⟩
    rw [hinit.1, fourRows_neg_skew_gram]
  obtain ⟨L, _, hL⟩ := fourRows_positive_skew_converges
    (fun n => (R n).submatrix pairedSwap pairedSwap) (legal_permute R hR pairedSwap)
      hr' (-z₀) p d₀ hp (by linarith) hd₀ hinit'
  exact convergence_of_permuted R hR pairedSwap L hL


-- CANONICALINITIAL-BEGIN
lemma rownorm_gram_eq_of_covariance_scale {n k : ℕ}
    (A : Matrix (Fin 4) (Fin n) ℝ) (B : Matrix (Fin 4) (Fin k) ℝ)
    (c : ℝ) (hc : 0 < c) (hAB : A * Aᵀ = c • (B * Bᵀ)) :
    rownorm A * (rownorm A)ᵀ = rownorm B * (rownorm B)ᵀ := by
  have hlen (i : Fin 4) : (∑ j, A i j ^ 2) = c * (∑ j, B i j ^ 2) := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i) hAB
  have hroot (i : Fin 4) : Real.sqrt (∑ j, A i j ^ 2) =
      Real.sqrt c * Real.sqrt (∑ j, B i j ^ 2) := by
    rw [hlen, Real.sqrt_mul hc.le]
  ext i j
  rw [rownorm_gram_entry, rownorm_gram_entry, hAB, hroot, hroot]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [show (Real.sqrt c * Real.sqrt (∑ l, B i l ^ 2)) *
      (Real.sqrt c * Real.sqrt (∑ l, B j l ^ 2)) =
      c * (Real.sqrt (∑ l, B i l ^ 2) * Real.sqrt (∑ l, B j l ^ 2)) by
    calc
      _ = (Real.sqrt c * Real.sqrt c) *
          (Real.sqrt (∑ l, B i l ^ 2) * Real.sqrt (∑ l, B j l ^ 2)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hc.le]]
  exact mul_div_mul_left _ _ hc.ne'

lemma posDef_triangular_covariance (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.PosDef) :
    ∃ z d c : ℝ, 0 < d ∧ 0 < c ∧
      FourLines.triangular d z 1 * (FourLines.triangular d z 1)ᵀ = c • M := by
  have hD : 0 < M.det := hM.det_pos
  have ha : 0 < M 0 0 := hM.diag_pos
  have hs : M 1 0 = M 0 1 := by simpa using hM.isHermitian.apply 0 1
  have hdet : M 0 0 * M 1 1 - M 0 1 ^ 2 = M.det := by
    rw [Matrix.det_fin_two, hs]
    ring
  let d := M 0 0 / Real.sqrt M.det
  let z := M 0 1 / Real.sqrt M.det
  let c := M 0 0 / M.det
  have hd : 0 < d := div_pos ha (Real.sqrt_pos.mpr hD)
  have hc : 0 < c := div_pos ha hD
  have h00 : d * d = c * M 0 0 := by
    dsimp [d, c]
    rw [div_mul_div_comm, Real.mul_self_sqrt hD.le]
    ring
  have h01 : d * z = c * M 0 1 := by
    dsimp [d, z, c]
    rw [div_mul_div_comm, Real.mul_self_sqrt hD.le]
    ring
  have h11 : z * z + 1 = c * M 1 1 := by
    dsimp [z, c]
    rw [div_mul_div_comm, Real.mul_self_sqrt hD.le]
    rw [show (1 : ℝ) = M.det / M.det from (div_self hD.ne').symm, ← add_div]
    rw [div_mul_eq_mul_div]
    congr 1
    nlinarith only [hdet]
  refine ⟨z, d, c, hd, hc, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FourLines.triangular, Matrix.mul_apply, Fin.sum_univ_two]
  · exact h00
  · exact h01
  · simpa only [hs, mul_comm z d] using h01
  · exact h11

lemma canonical_initial_fourRows (X : Matrix (Fin 4) (Fin 2) ℝ)
    (hX : ∀ i, ∑ j, X i j ^ 2 = 1) (p : ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℝ) (hT : T.det ≠ 0)
    (s : Fin 4 → ℝ) (hs : ∀ i, 0 < s i)
    (hrep : X = diagonal s * fourCanonicalRows p * T) :
    ∃ z d : ℝ, 0 < d ∧ AreGramVectors (X * Xᵀ) (FourLines.fourRows z p d) := by
  have hpsd : (T * Tᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose T
  have hpd : (T * Tᵀ).PosDef := hpsd.posDef_iff_det_ne_zero.mpr
    (by simpa only [Matrix.det_mul, Matrix.det_transpose] using mul_ne_zero hT hT)
  obtain ⟨z, d, c, hd, hc, hC⟩ := posDef_triangular_covariance (T * Tᵀ) hpd
  let C := FourLines.triangular d z 1
  have hcov : (fourCanonicalRows p * C) * (fourCanonicalRows p * C)ᵀ =
      c • ((fourCanonicalRows p * T) * (fourCanonicalRows p * T)ᵀ) := by
    calc
      _ = fourCanonicalRows p * (C * Cᵀ) * (fourCanonicalRows p)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [show C * Cᵀ = c • (T * Tᵀ) from hC]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have hnormal : rownorm (fourCanonicalRows p * T) = X := by
    calc
      _ = rownorm (diagonal s * (fourCanonicalRows p * T)) :=
        (rownorm_pos_diagonal (fourCanonicalRows p * T) s hs).symm
      _ = rownorm X := by rw [← Matrix.mul_assoc, ← hrep]
      _ = X := rownorm_unit X hX
  have hnormalC : rownorm (fourCanonicalRows p * C) = FourLines.fourRows z p d :=
    FourLines.canonical_rownorm z p d
  have hgram := rownorm_gram_eq_of_covariance_scale
    (fourCanonicalRows p * C) (fourCanonicalRows p * T) c hc hcov
  rw [hnormal, hnormalC] at hgram
  exact ⟨z, d, hd, hgram.symm, FourLines.fourRows_unit z p d⟩

lemma four_lines_initial_fourRows (R : Matrix (Fin 4) (Fin 4) ℝ)
    (X : Matrix (Fin 4) (Fin 2) ℝ) (hX : AreGramVectors R X)
    (hlines : ∀ i j, i ≠ j → Submodule.span ℝ {X i} ≠ Submodule.span ℝ {X j})
    (hsep : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < X i ⬝ᵥ u) :
    ∃ (π : Equiv.Perm (Fin 4)) (p z d : ℝ),
      1 < p ∧ 0 < d ∧ AreGramVectors (R.submatrix π π) (FourLines.fourRows z p d) := by
  have hne (i : Fin 4) : X i ≠ 0 := by
    intro hz
    have hi := hX.2 i
    simp [hz] at hi
  obtain ⟨π, a, b, c, d, ha, hb, hc, hd, horder, hqi, h0, h1⟩ :=
    four_vectors_ordered_negative_pair X hne hlines hsep
  obtain ⟨p, T, s, hp, hT, hs, hcanon⟩ :=
    negative_pair_canonical (X (π 2)) (X (π 3)) a b c d ha hb hc hd horder hqi
  let Y : Matrix (Fin 4) (Fin 2) ℝ := fun i => X (π i)
  have hY : ∀ i, ∑ j, Y i j ^ 2 = 1 := fun i => hX.2 (π i)
  have heq : Y = diagonal s * fourCanonicalRows p * T := by
    rw [← hcanon]
    ext i j
    fin_cases i
    · exact congrFun h0 j
    · exact congrFun h1 j
    · rfl
    · rfl
  obtain ⟨z, e, he, hgram⟩ := canonical_initial_fourRows Y hY p T hT s hs heq
  refine ⟨π, p, z, e, hp, he, ?_⟩
  have hR : R.submatrix π π = Y * Yᵀ := by
    rw [hX.1]
    ext i j
    rfl
  rwa [← hR] at hgram


lemma permutation_pair (i j : Fin 4) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧ π 1 = j := by
  refine ⟨Equiv.swap 0 i * Equiv.swap 1 ((Equiv.swap 0 i) j), ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def] at *

lemma equal_unit_lines_sign (X : Matrix (Fin 4) (Fin 2) ℝ)
    (hX : ∀ i, ∑ j, X i j ^ 2 = 1)
    (hline : Submodule.span ℝ {X 0} = Submodule.span ℝ {X 1}) :
    X 1 = X 0 ∨ X 1 = -X 0 := by
  have hne : X 0 ≠ 0 := by
    intro hz
    have hh := hX 0
    simp [hz] at hh
  have hunit (i : Fin 4) : X i ⬝ᵥ X i = 1 := by simpa [dotProduct,pow_two] using hX i
  obtain ⟨s,hs⟩ := FixedPoints.Proofs.GC4.boundary_principle.unit_same_line
    (Submodule.span ℝ {X 0}) (finrank_span_singleton hne) (X 0) (X 1)
    (Submodule.mem_span_singleton_self _) (by rw [hline]; exact Submodule.mem_span_singleton_self _)
    (hunit 0) (hunit 1)
  rcases FixedPoints.Proofs.GC4.boundary_principle.sg_sign s with hm | hp
  · right
    simpa [hm] using hs
  · left
    simpa [hp] using hs

lemma three_line_cross_ne_zero (X : Matrix (Fin 4) (Fin 2) ℝ)
    (hX : ∀ i, X i ≠ 0)
    (hline : Submodule.span ℝ {X 0} = Submodule.span ℝ {X 1})
    (hnot : ¬ ∃ L₁ L₂ : Submodule ℝ (Fin 2 → ℝ),
      IsPlanarLine L₁ ∧ IsPlanarLine L₂ ∧ ∀ i, X i ∈ L₁ ∨ X i ∈ L₂) :
    (X 0 0*X 2 1-X 0 1*X 2 0 ≠ 0) ∧
    (X 0 0*X 3 1-X 0 1*X 3 0 ≠ 0) ∧
    (X 2 0*X 3 1-X 2 1*X 3 0 ≠ 0) := by
  have hm (i : Fin 4) : X i ∈ Submodule.span ℝ {X i} := Submodule.mem_span_singleton_self _
  have h1 : X 1 ∈ Submodule.span ℝ {X 0} := by rw [hline]; exact hm 1
  constructor
  · intro hz
    have heq := FixedPoints.Proofs.GC4.singular_metric_limit.span_eq_of_cross
      (X 0) (X 2) (hX 0) (hX 2) hz
    apply hnot
    refine ⟨Submodule.span ℝ {X 0}, Submodule.span ℝ {X 3},
      finrank_span_singleton (hX 0), finrank_span_singleton (hX 3), ?_⟩
    intro i
    fin_cases i
    · exact Or.inl (hm 0)
    · exact Or.inl h1
    · left; rw [heq]; exact hm 2
    · exact Or.inr (hm 3)
  · constructor
    · intro hz
      have heq := FixedPoints.Proofs.GC4.singular_metric_limit.span_eq_of_cross
        (X 0) (X 3) (hX 0) (hX 3) hz
      apply hnot
      refine ⟨Submodule.span ℝ {X 0}, Submodule.span ℝ {X 2},
        finrank_span_singleton (hX 0), finrank_span_singleton (hX 2), ?_⟩
      intro i
      fin_cases i
      · exact Or.inl (hm 0)
      · exact Or.inl h1
      · exact Or.inr (hm 2)
      · left; rw [heq]; exact hm 3
    · intro hz
      have heq := FixedPoints.Proofs.GC4.singular_metric_limit.span_eq_of_cross
        (X 2) (X 3) (hX 2) (hX 3) hz
      apply hnot
      refine ⟨Submodule.span ℝ {X 0}, Submodule.span ℝ {X 2},
        finrank_span_singleton (hX 0), finrank_span_singleton (hX 2), ?_⟩
      intro i
      fin_cases i
      · exact Or.inl (hm 0)
      · exact Or.inl h1
      · exact Or.inr (hm 2)
      · right; rw [heq]; exact hm 3

lemma repeated_line_permutation (X : Matrix (Fin 4) (Fin 2) ℝ)
    (hX : ∀ i, ∑ j, X i j ^ 2 = 1)
    (hnot : ¬ ∃ L₁ L₂ : Submodule ℝ (Fin 2 → ℝ),
      IsPlanarLine L₁ ∧ IsPlanarLine L₂ ∧ ∀ i, X i ∈ L₁ ∨ X i ∈ L₂)
    (hdist : ¬ ∀ i j : Fin 4, i ≠ j → Submodule.span ℝ {X i} ≠ Submodule.span ℝ {X j}) :
    ∃ π : Equiv.Perm (Fin 4),
      (X (π 1) = X (π 0) ∨ X (π 1) = -X (π 0)) ∧
      (X (π 0) 0*X (π 2) 1-X (π 0) 1*X (π 2) 0 ≠ 0) ∧
      (X (π 0) 0*X (π 3) 1-X (π 0) 1*X (π 3) 0 ≠ 0) ∧
      (X (π 2) 0*X (π 3) 1-X (π 2) 1*X (π 3) 0 ≠ 0) := by
  push Not at hdist
  obtain ⟨i,j,hij,hline⟩ := hdist
  obtain ⟨π,hπ0,hπ1⟩ := permutation_pair i j hij
  let Y : Matrix (Fin 4) (Fin 2) ℝ := fun i => X (π i)
  have hy : ∀ i, ∑ j, Y i j ^ 2 = 1 := fun i => hX (π i)
  have hyne (i : Fin 4) : Y i ≠ 0 := by intro hz; have hh := hy i; simp [hz] at hh
  have heq : Submodule.span ℝ {Y 0} = Submodule.span ℝ {Y 1} := by simpa [Y,hπ0,hπ1] using hline
  have hn : ¬ ∃ L₁ L₂ : Submodule ℝ (Fin 2 → ℝ),
      IsPlanarLine L₁ ∧ IsPlanarLine L₂ ∧ ∀ i, Y i ∈ L₁ ∨ Y i ∈ L₂ := by
    rintro ⟨L₁,L₂,h₁,h₂,hh⟩
    apply hnot
    refine ⟨L₁,L₂,h₁,h₂,?_⟩
    intro i
    simpa [Y] using hh (π.symm i)
  exact ⟨π,equal_unit_lines_sign Y hy heq,three_line_cross_ne_zero Y hyne heq hn⟩


namespace Reflection

noncomputable def horizontal (u v : ℝ) := (u + v) ^ 2
noncomputable def vertical (u v : ℝ) := 4 - 2 * (u ^ 2 + v ^ 2)
noncomputable def gap (u v : ℝ) := 3 * u ^ 2 + 2 * u * v + 3 * v ^ 2 - 4
noncomputable def residual (u v un : ℝ) :=
  un ^ 2 * (u ^ 2 * horizontal u v + (1 - u ^ 2) * vertical u v) -
    u ^ 2 * horizontal u v

lemma gap_eq (u v : ℝ) : gap u v = horizontal u v - vertical u v := by
  simp [gap, horizontal, vertical]
  ring

lemma gap_symm (u v : ℝ) : gap u v = gap v u := by
  simp [gap]
  ring

lemma entries_positive (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    0 < horizontal u v ∧ 0 < vertical u v := by
  constructor
  · exact sq_pos_of_pos (add_pos hu.1 hv.1)
  · dsimp [vertical]
    nlinarith [sq_nonneg (u - 1), sq_nonneg (v - 1)]

lemma residual_identity (u v un : ℝ) (hrec : residual u v un = 0) :
    (u ^ 2 * horizontal u v + (1 - u ^ 2) * vertical u v) * (un ^ 2 - u ^ 2) =
      u ^ 2 * (1 - u ^ 2) * gap u v := by
  rw [gap_eq]
  dsimp [residual] at hrec
  linear_combination hrec

lemma residual_step_up (u v un : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1)
    (hun : 0 < un) (hg : 0 < gap u v) (hrec : residual u v un = 0) : u < un := by
  have hA := (entries_positive u v hu hv).1
  have hC := (entries_positive u v hu hv).2
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have hden : 0 < u ^ 2 * horizontal u v + (1 - u ^ 2) * vertical u v := by positivity
  have hh := residual_identity u v un hrec
  have hprod : 0 < (u ^ 2 * horizontal u v + (1 - u ^ 2) * vertical u v) *
      (un ^ 2 - u ^ 2) := by
    rw [hh]
    exact mul_pos (mul_pos (sq_pos_of_pos hu.1) hu2) hg
  have hdiff := (mul_pos_iff_of_pos_left hden).mp hprod
  nlinarith

lemma residual_step_down (u v un : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1)
    (hun : 0 < un) (hg : gap u v < 0) (hrec : residual u v un = 0) : un < u := by
  have hA := (entries_positive u v hu hv).1
  have hC := (entries_positive u v hu hv).2
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have hden : 0 < u ^ 2 * horizontal u v + (1 - u ^ 2) * vertical u v := by positivity
  have hh := residual_identity u v un hrec
  have hprod : 0 < (u ^ 2 * horizontal u v + (1 - u ^ 2) * vertical u v) *
      (u ^ 2 - un ^ 2) := by
    have hh' : (u ^ 2 * horizontal u v + (1 - u ^ 2) * vertical u v) *
        (u ^ 2 - un ^ 2) = u ^ 2 * (1 - u ^ 2) * (-gap u v) := by linarith only [hh]
    rw [hh']
    exact mul_pos (mul_pos (sq_pos_of_pos hu.1) hu2) (neg_pos.mpr hg)
  have hdiff := (mul_pos_iff_of_pos_left hden).mp hprod
  nlinarith

lemma gap_monotone (u v un vn : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hup : u ≤ un) (hvp : v ≤ vn) : gap u v ≤ gap un vn := by
  have hprod := mul_le_mul hup hvp hv (hu.trans hup)
  have hu2 := (sq_le_sq₀ hu (hu.trans hup)).mpr hup
  have hv2 := (sq_le_sq₀ hv (hv.trans hvp)).mpr hvp
  dsimp [gap]
  nlinarith only [hprod, hu2, hv2]

lemma residual_limit (u v : ℕ → ℝ) (U V : ℝ)
    (hu : Tendsto u atTop (nhds U)) (hv : Tendsto v atTop (nhds V))
    (hrec : ∀ n, residual (u n) (v n) (u (n + 1)) = 0) :
    U ^ 2 * (1 - U ^ 2) * gap U V = 0 := by
  have hshift : Tendsto (fun n => u (n + 1)) atTop (nhds U) :=
    hu.comp (tendsto_add_atTop_nat 1)
  have hc : Continuous (fun x : ℝ × (ℝ × ℝ) => residual x.1 x.2.1 x.2.2) := by
    unfold residual horizontal vertical
    fun_prop
  have hl := hc.continuousAt.tendsto.comp (hu.prodMk_nhds (hv.prodMk_nhds hshift))
  have heq : (fun n => residual (u n) (v n) (u (n + 1))) = fun _ => (0 : ℝ) :=
    funext hrec
  change Tendsto (fun n => residual (u n) (v n) (u (n + 1))) atTop
    (nhds (residual U V U)) at hl
  rw [heq] at hl
  have hr : residual U V U = 0 := tendsto_nhds_unique hl tendsto_const_nhds
  have hid := residual_identity U V U hr
  simpa using hid.symm

lemma increasing_orbit_tends_one (u v : ℕ → ℝ)
    (hu : ∀ n, 0 < u n ∧ u n < 1) (hv : ∀ n, 0 < v n ∧ v n < 1)
    (hru : ∀ n, residual (u n) (v n) (u (n + 1)) = 0)
    (hrv : ∀ n, residual (v n) (u n) (v (n + 1)) = 0)
    (hg0 : 0 < gap (u 0) (v 0)) :
    Tendsto u atTop (nhds 1) ∧ Tendsto v atTop (nhds 1) := by
  have hstep : ∀ n, 0 < gap (u n) (v n) ∧ u n < u (n + 1) ∧ v n < v (n + 1) := by
    intro n
    induction n with
    | zero =>
      exact ⟨hg0, residual_step_up _ _ _ (hu 0) (hv 0) (hu 1).1 hg0 (hru 0),
        residual_step_up _ _ _ (hv 0) (hu 0) (hv 1).1 (by rwa [gap_symm]) (hrv 0)⟩
    | succ n ih =>
      have hg : 0 < gap (u (n + 1)) (v (n + 1)) := lt_of_lt_of_le ih.1
        (gap_monotone _ _ _ _ (hu n).1.le (hv n).1.le ih.2.1.le ih.2.2.le)
      exact ⟨hg, residual_step_up _ _ _ (hu _) (hv _) (hu _).1 hg (hru _),
        residual_step_up _ _ _ (hv _) (hu _) (hv _).1 (by rwa [gap_symm]) (hrv _)⟩
  have hmu : Monotone u := monotone_nat_of_le_succ (fun n => (hstep n).2.1.le)
  have hmv : Monotone v := monotone_nat_of_le_succ (fun n => (hstep n).2.2.le)
  have hbu : BddAbove (Set.range u) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hu n).2.le⟩
  have hbv : BddAbove (Set.range v) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hv n).2.le⟩
  let U := ⨆ n, u n
  let V := ⨆ n, v n
  have hU : Tendsto u atTop (nhds U) := tendsto_atTop_ciSup hmu hbu
  have hV : Tendsto v atTop (nhds V) := tendsto_atTop_ciSup hmv hbv
  have hUlo : u 0 ≤ U := ge_of_tendsto' hU (fun n => hmu (Nat.zero_le n))
  have hVlo : v 0 ≤ V := ge_of_tendsto' hV (fun n => hmv (Nat.zero_le n))
  have hU0 : 0 < U := (hu 0).1.trans_le hUlo
  have hV0 : 0 < V := (hv 0).1.trans_le hVlo
  have hU1 : U ≤ 1 := le_of_tendsto' hU (fun n => (hu n).2.le)
  have hV1 : V ≤ 1 := le_of_tendsto' hV (fun n => (hv n).2.le)
  have hg : 0 < gap U V := hg0.trans_le
    (gap_monotone _ _ _ _ (hu 0).1.le (hv 0).1.le hUlo hVlo)
  have hlimu := residual_limit u v U V hU hV hru
  have hlimv := residual_limit v u V U hV hU hrv
  rw [gap_symm V U] at hlimv
  have hUeq : U = 1 := by
    have hh := (mul_eq_zero.mp hlimu).resolve_right hg.ne'
    have hh' := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 hU0.ne')
    nlinarith
  have hVeq : V = 1 := by
    have hh := (mul_eq_zero.mp hlimv).resolve_right hg.ne'
    have hh' := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 hV0.ne')
    nlinarith
  exact ⟨hUeq ▸ hU, hVeq ▸ hV⟩

lemma decreasing_orbit_tends_zero (u v : ℕ → ℝ)
    (hu : ∀ n, 0 < u n ∧ u n < 1) (hv : ∀ n, 0 < v n ∧ v n < 1)
    (hru : ∀ n, residual (u n) (v n) (u (n + 1)) = 0)
    (hrv : ∀ n, residual (v n) (u n) (v (n + 1)) = 0)
    (hg0 : gap (u 0) (v 0) < 0) :
    Tendsto u atTop (nhds 0) ∧ Tendsto v atTop (nhds 0) := by
  have hstep : ∀ n, gap (u n) (v n) < 0 ∧ u (n + 1) < u n ∧ v (n + 1) < v n := by
    intro n
    induction n with
    | zero =>
      exact ⟨hg0, residual_step_down _ _ _ (hu 0) (hv 0) (hu 1).1 hg0 (hru 0),
        residual_step_down _ _ _ (hv 0) (hu 0) (hv 1).1 (by rwa [gap_symm]) (hrv 0)⟩
    | succ n ih =>
      have hg : gap (u (n + 1)) (v (n + 1)) < 0 := lt_of_le_of_lt
        (gap_monotone _ _ _ _ (hu (n + 1)).1.le (hv (n + 1)).1.le ih.2.1.le ih.2.2.le) ih.1
      exact ⟨hg, residual_step_down _ _ _ (hu _) (hv _) (hu _).1 hg (hru _),
        residual_step_down _ _ _ (hv _) (hu _) (hv _).1 (by rwa [gap_symm]) (hrv _)⟩
  have hmu : Antitone u := antitone_nat_of_succ_le (fun n => (hstep n).2.1.le)
  have hmv : Antitone v := antitone_nat_of_succ_le (fun n => (hstep n).2.2.le)
  have hbu : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hu n).1.le⟩
  have hbv : BddBelow (Set.range v) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hv n).1.le⟩
  let U := ⨅ n, u n
  let V := ⨅ n, v n
  have hU : Tendsto u atTop (nhds U) := tendsto_atTop_ciInf hmu hbu
  have hV : Tendsto v atTop (nhds V) := tendsto_atTop_ciInf hmv hbv
  have hUhi : U ≤ u 0 := le_of_tendsto' hU (fun n => hmu (Nat.zero_le n))
  have hVhi : V ≤ v 0 := le_of_tendsto' hV (fun n => hmv (Nat.zero_le n))
  have hU1 : U < 1 := hUhi.trans_lt (hu 0).2
  have hV1 : V < 1 := hVhi.trans_lt (hv 0).2
  have hU0 : 0 ≤ U := ge_of_tendsto' hU (fun n => (hu n).1.le)
  have hV0 : 0 ≤ V := ge_of_tendsto' hV (fun n => (hv n).1.le)
  have hg : gap U V < 0 :=
    (gap_monotone _ _ _ _ hU0 hV0 hUhi hVhi).trans_lt hg0
  have hlimu := residual_limit u v U V hU hV hru
  have hlimv := residual_limit v u V U hV hU hrv
  rw [gap_symm V U] at hlimv
  have hUeq : U = 0 := by
    have hh := (mul_eq_zero.mp hlimu).resolve_right hg.ne
    have hh' := (mul_eq_zero.mp hh).resolve_right (show 1 - U ^ 2 ≠ 0 by nlinarith [sq_nonneg (U - 1)])
    nlinarith
  have hVeq : V = 0 := by
    have hh := (mul_eq_zero.mp hlimv).resolve_right hg.ne
    have hh' := (mul_eq_zero.mp hh).resolve_right (show 1 - V ^ 2 ≠ 0 by nlinarith [sq_nonneg (V - 1)])
    nlinarith
  exact ⟨hUeq ▸ hU, hVeq ▸ hV⟩

lemma residual_step_eq (u v un : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1)
    (hun : 0 < un) (hg : gap u v = 0) (hrec : residual u v un = 0) : un = u := by
  have hA := (entries_positive u v hu hv).1
  have hC := (entries_positive u v hu hv).2
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have hden : 0 < u ^ 2 * horizontal u v + (1 - u ^ 2) * vertical u v := by positivity
  have hh := residual_identity u v un hrec
  rw [hg, mul_zero] at hh
  have hs := (mul_eq_zero.mp hh).resolve_left hden.ne'
  nlinarith

lemma zero_gap_stationary (u v : ℕ → ℝ)
    (hu : ∀ n, 0 < u n ∧ u n < 1) (hv : ∀ n, 0 < v n ∧ v n < 1)
    (hru : ∀ n, residual (u n) (v n) (u (n + 1)) = 0)
    (hrv : ∀ n, residual (v n) (u n) (v (n + 1)) = 0)
    (hg0 : gap (u 0) (v 0) = 0) :
    ∀ n, u n = u 0 ∧ v n = v 0 := by
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hg : gap (u n) (v n) = 0 := by rw [ih.1, ih.2, hg0]
    exact ⟨(residual_step_eq _ _ _ (hu n) (hv n) (hu _).1 hg (hru n)).trans ih.1,
      (residual_step_eq _ _ _ (hv n) (hu n) (hv _).1 (by rwa [gap_symm]) (hrv n)).trans ih.2⟩

noncomputable def rows (u v : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![u, Real.sqrt (1 - u ^ 2); u, -Real.sqrt (1 - u ^ 2);
    -v, Real.sqrt (1 - v ^ 2); -v, -Real.sqrt (1 - v ^ 2)]

lemma rows_scatter (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    FixedPoints.GC4.gramScatter (rows u v) = !![horizontal u v, 0; 0, vertical u v] := by
  have husq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (u - 1)])
  have hvsq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (v - 1)])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FixedPoints.GC4.gramScatter, Matrix.mul_apply, FixedPoints.H, FixedPoints.onesMat,
      rows, Fin.sum_univ_four, horizontal, vertical] <;>
    nlinarith only [husq, hvsq]

lemma rows_unit (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (i : Fin 4) : ∑ j, rows u v i j ^ 2 = 1 := by
  have husq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (u - 1)])
  have hvsq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (v - 1)])
  fin_cases i <;> simp [rows, Fin.sum_univ_two, husq, hvsq]

lemma rows_gram_tendsto (u v : ℕ → ℝ) (U V : ℝ)
    (hu : Tendsto u atTop (nhds U)) (hv : Tendsto v atTop (nhds V)) :
    Tendsto (fun n => rows (u n) (v n) * (rows (u n) (v n))ᵀ) atTop
      (nhds (rows U V * (rows U V)ᵀ)) := by
  have hsu : Tendsto (fun n => Real.sqrt (1 - u n ^ 2)) atTop
      (nhds (Real.sqrt (1 - U ^ 2))) := (tendsto_const_nhds.sub (hu.pow 2)).sqrt
  have hsv : Tendsto (fun n => Real.sqrt (1 - v n ^ 2)) atTop
      (nhds (Real.sqrt (1 - V ^ 2))) := (tendsto_const_nhds.sub (hv.pow 2)).sqrt
  have hr : ∀ i j, Tendsto (fun n => rows (u n) (v n) i j) atTop (nhds (rows U V i j)) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hu
    · exact hsu
    · exact hu
    · exact hsu.neg
    · exact hv.neg
    · exact hsv
    · exact hv.neg
    · exact hsv.neg
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using
    ((hr i 0).mul (hr j 0)).add ((hr i 1).mul (hr j 1))

lemma reflection_orbit_converges (u v : ℕ → ℝ)
    (hu : ∀ n, 0 < u n ∧ u n < 1) (hv : ∀ n, 0 < v n ∧ v n < 1)
    (hru : ∀ n, residual (u n) (v n) (u (n + 1)) = 0)
    (hrv : ∀ n, residual (v n) (u n) (v (n + 1)) = 0) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      Tendsto (fun n => rows (u n) (v n) * (rows (u n) (v n))ᵀ) atTop (nhds L) := by
  rcases lt_trichotomy (gap (u 0) (v 0)) 0 with hg | hg | hg
  · obtain ⟨hU, hV⟩ := decreasing_orbit_tends_zero u v hu hv hru hrv hg
    exact ⟨_, rows_gram_tendsto u v 0 0 hU hV⟩
  · have hstationary := zero_gap_stationary u v hu hv hru hrv hg
    refine ⟨rows (u 0) (v 0) * (rows (u 0) (v 0))ᵀ, ?_⟩
    have heq : (fun n => rows (u n) (v n) * (rows (u n) (v n))ᵀ) =
        fun _ => rows (u 0) (v 0) * (rows (u 0) (v 0))ᵀ := by
      funext n
      rw [(hstationary n).1, (hstationary n).2]
    rw [heq]
    exact tendsto_const_nhds
  · obtain ⟨hU, hV⟩ := increasing_orbit_tends_one u v hu hv hru hrv hg
    exact ⟨_, rows_gram_tendsto u v 1 1 hU hV⟩

noncomputable def latitudeUpdate (u a c : ℝ) : ℝ :=
  u * Real.sqrt a / Real.sqrt (u ^ 2 * a + (1 - u ^ 2) * c)

lemma latitudeUpdate_spec (u a c : ℝ) (hu : 0 < u ∧ u < 1) (ha : 0 < a) (hc : 0 < c) :
    0 < latitudeUpdate u a c ∧ latitudeUpdate u a c < 1 ∧
      latitudeUpdate u a c ^ 2 * (u ^ 2 * a + (1 - u ^ 2) * c) = u ^ 2 * a := by
  have hu0 := hu.1
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have hden : 0 < u ^ 2 * a + (1 - u ^ 2) * c := by positivity
  have hnext : 0 < latitudeUpdate u a c := by unfold latitudeUpdate; positivity
  have hsquare : latitudeUpdate u a c ^ 2 =
      u ^ 2 * a / (u ^ 2 * a + (1 - u ^ 2) * c) := by
    simp only [latitudeUpdate, div_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hden.le]
  have hs1 : latitudeUpdate u a c ^ 2 < 1 := by
    rw [hsquare]
    apply (div_lt_one hden).mpr
    nlinarith [mul_pos hu2 hc]
  refine ⟨hnext, by nlinarith, ?_⟩
  rw [hsquare]
  field_simp

noncomputable def next (u v : ℝ) : ℝ := latitudeUpdate u (horizontal u v) (vertical u v)

lemma next_spec (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    0 < next u v ∧ next u v < 1 ∧ residual u v (next u v) = 0 := by
  obtain ⟨ha, hc⟩ := entries_positive u v hu hv
  obtain ⟨h0, h1, heq⟩ := latitudeUpdate_spec u (horizontal u v) (vertical u v) hu ha hc
  exact ⟨h0, h1, by dsimp [residual, next]; linarith only [heq]⟩

lemma latitude_second (u a c : ℝ) (hu : 0 < u ∧ u < 1) (ha : 0 < a) (hc : 0 < c) :
    Real.sqrt (1 - u ^ 2) * Real.sqrt c /
      Real.sqrt (u ^ 2 * a + (1 - u ^ 2) * c) =
        Real.sqrt (1 - latitudeUpdate u a c ^ 2) := by
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have hden : 0 < u ^ 2 * a + (1 - u ^ 2) * c := by positivity
  obtain ⟨hnext0, hnext1, hspec⟩ := latitudeUpdate_spec u a c hu ha hc
  symm
  apply (Real.sqrt_eq_iff_eq_sq
    (by nlinarith [sq_nonneg (latitudeUpdate u a c - 1)]) (by positivity)).mpr
  rw [div_pow, mul_pow, Real.sq_sqrt hu2.le, Real.sq_sqrt hc.le, Real.sq_sqrt hden.le]
  apply (eq_div_iff hden.ne').mpr
  nlinarith only [hspec]

lemma latitude_norm (u a c : ℝ) (hu : 0 < u ∧ u < 1) (ha : 0 < a) (hc : 0 < c) :
    Real.sqrt ((u * Real.sqrt a) ^ 2 + (Real.sqrt (1 - u ^ 2) * Real.sqrt c) ^ 2) =
      Real.sqrt (u ^ 2 * a + (1 - u ^ 2) * c) := by
  congr 1
  rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le,
    Real.sq_sqrt (by nlinarith [sq_nonneg (u - 1)])]

lemma rows_diagonal_update (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    FixedPoints.GC4.rownorm
      (rows u v * !![Real.sqrt (horizontal u v), 0; 0, Real.sqrt (vertical u v)]) =
      rows (next u v) (next v u) := by
  obtain ⟨ha, hc⟩ := entries_positive u v hu hv
  have hAsym : horizontal v u = horizontal u v := by simp [horizontal, add_comm]
  have hCsym : vertical v u = vertical u v := by simp [vertical, add_comm]
  have hnu := latitude_norm u (horizontal u v) (vertical u v) hu ha hc
  have hnv := latitude_norm v (horizontal u v) (vertical u v) hv ha hc
  have hsu := latitude_second u (horizontal u v) (vertical u v) hu ha hc
  have hsv := latitude_second v (horizontal u v) (vertical u v) hv ha hc
  have hfu : u * Real.sqrt (horizontal u v) /
      Real.sqrt (u ^ 2 * horizontal u v + (1 - u ^ 2) * vertical u v) = next u v := rfl
  have hfv : v * Real.sqrt (horizontal u v) /
      Real.sqrt (v ^ 2 * horizontal u v + (1 - v ^ 2) * vertical u v) = next v u := by
    simp only [next, latitudeUpdate, hAsym, hCsym]
  change Real.sqrt (1 - u ^ 2) * Real.sqrt (vertical u v) /
      Real.sqrt (u ^ 2 * horizontal u v + (1 - u ^ 2) * vertical u v) =
        Real.sqrt (1 - next u v ^ 2) at hsu
  have hsv' : Real.sqrt (1 - v ^ 2) * Real.sqrt (vertical u v) /
      Real.sqrt (v ^ 2 * horizontal u v + (1 - v ^ 2) * vertical u v) =
        Real.sqrt (1 - next v u ^ 2) := by
    simpa only [next, hAsym, hCsym] using hsv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FixedPoints.GC4.rownorm, rows, Matrix.mul_apply, Fin.sum_univ_two,
      hnu, hnv, hfu, hfv, hsu, hsv', neg_div]

noncomputable def orbit (u v : ℝ) : ℕ → ℝ × ℝ
  | 0 => (u, v)
  | n + 1 => (next (orbit u v n).1 (orbit u v n).2,
    next (orbit u v n).2 (orbit u v n).1)

lemma orbit_bounds (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    ∀ n, (0 < (orbit u v n).1 ∧ (orbit u v n).1 < 1) ∧
      (0 < (orbit u v n).2 ∧ (orbit u v n).2 < 1) := by
  intro n
  induction n with
  | zero => exact ⟨hu, hv⟩
  | succ n ih =>
    exact ⟨⟨(next_spec _ _ ih.1 ih.2).1, (next_spec _ _ ih.1 ih.2).2.1⟩,
      ⟨(next_spec _ _ ih.2 ih.1).1, (next_spec _ _ ih.2 ih.1).2.1⟩⟩

lemma orbit_gram_converges (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      Tendsto (fun n => rows (orbit u v n).1 (orbit u v n).2 *
        (rows (orbit u v n).1 (orbit u v n).2)ᵀ) atTop (nhds L) := by
  have hb := orbit_bounds u v hu hv
  apply reflection_orbit_converges _ _ (fun n => (hb n).1) (fun n => (hb n).2)
  · intro n
    exact (next_spec _ _ (hb n).1 (hb n).2).2.2
  · intro n
    exact (next_spec _ _ (hb n).2 (hb n).1).2.2

open FixedPoints.GC4

lemma rownorm_gram_entry {n : ℕ} (A : Matrix (Fin 4) (Fin n) ℝ) (i j : Fin 4) :
    (rownorm A * (rownorm A)ᵀ) i j = (A * Aᵀ) i j /
      (Real.sqrt (∑ k, A i k ^ 2) * Real.sqrt (∑ k, A j k ^ 2)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rownorm, Matrix.of_apply,
    div_mul_div_comm, Finset.sum_div]

lemma rownorm_gram_of_covariance {n : ℕ}
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (A : Matrix (Fin 4) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (hA : A * Aᵀ = c • (R * H 4 * R)) : AreGramVectors (pearson R) (rownorm A) := by
  have hlen (i : Fin 4) : (∑ k, A i k ^ 2) = c * rowLenSq R i := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two, rowLenSq,
      Matrix.smul_apply, smul_eq_mul] using congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i) hA
  have hroot (i : Fin 4) : Real.sqrt (∑ k, A i k ^ 2) = Real.sqrt c * rowLen R i := by
    rw [hlen, Real.sqrt_mul hc.le]
    rfl
  have hgram : pearson R = rownorm A * (rownorm A)ᵀ := by
    ext i j
    rw [rownorm_gram_entry, hA, hroot, hroot]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show (Real.sqrt c * rowLen R i) * (Real.sqrt c * rowLen R j) =
        c * (rowLen R i * rowLen R j) by
      calc
        _ = (Real.sqrt c * Real.sqrt c) * (rowLen R i * rowLen R j) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hc.le]]
    rw [mul_div_mul_left _ _ hc.ne']
    simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  refine ⟨hgram, ?_⟩
  intro i
  have hdiag := ((FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 R hR).2.1 i
  rw [hgram] at hdiag
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hdiag

lemma rownorm_update_of_scaled_scatter {n : ℕ}
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (Y : Matrix (Fin 4) (Fin n) ℝ) (hY : AreGramVectors R Y)
    (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (hB : B * Bᵀ = c • gramScatter Y) :
    AreGramVectors (pearson R) (rownorm (Y * B)) := by
  apply rownorm_gram_of_covariance R hR (Y * B) c hc
  calc
    (Y * B) * (Y * B)ᵀ = Y * (B * Bᵀ) * Yᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = c • (R * H 4 * R) := by
      rw [hB, hY.1]
      simp only [Matrix.mul_smul, Matrix.smul_mul, gramScatter, Matrix.mul_assoc]

lemma rows_pearson_update (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1)
    (hY : AreGramVectors R (rows u v)) :
    AreGramVectors (pearson R) (rows (next u v) (next v u)) := by
  obtain ⟨ha, hc⟩ := entries_positive u v hu hv
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.sqrt (horizontal u v), 0; 0, Real.sqrt (vertical u v)]
  have hB : B * Bᵀ = (1 : ℝ) • gramScatter (rows u v) := by
    rw [one_smul, rows_scatter u v ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  have hup := rownorm_update_of_scaled_scatter R hR (rows u v) hY B 1 (by norm_num) hB
  change AreGramVectors (pearson R) (rownorm (rows u v *
    !![Real.sqrt (horizontal u v), 0; 0, Real.sqrt (vertical u v)])) at hup
  rw [rows_diagonal_update u v hu hv] at hup
  exact hup

lemma zero_gap_fixed (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1)
    (hY : AreGramVectors R (rows u v)) (hg : gap u v = 0) : pearson R = R := by
  have hun : next u v = u := residual_step_eq u v (next u v) hu hv
    (next_spec u v hu hv).1 hg (next_spec u v hu hv).2.2
  have hvn : next v u = v := residual_step_eq v u (next v u) hv hu
    (next_spec v u hv hu).1 (by rwa [gap_symm]) (next_spec v u hv hu).2.2
  have hnext := rows_pearson_update R hR u v hu hv hY
  rw [hun, hvn] at hnext
  exact hnext.1.trans hY.1.symm

lemma convergence_of_reflection (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1)
    (hY : AreGramVectors (R 0) (rows u v)) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  have hb := orbit_bounds u v hu hv
  have hgram : ∀ n, AreGramVectors (R n) (rows (orbit u v n).1 (orbit u v n).2) := by
    intro n
    induction n with
    | zero => exact hY
    | succ n ih =>
      rw [hR.2]
      exact rows_pearson_update (R n) (hR.1 n) _ _ (hb n).1 (hb n).2 ih
  obtain ⟨L, hL⟩ := orbit_gram_converges u v hu hv
  refine ⟨L, ?_⟩
  have heq : R = fun n => rows (orbit u v n).1 (orbit u v n).2 *
      (rows (orbit u v n).1 (orbit u v n).2)ᵀ := funext (fun n => (hgram n).1)
  rwa [heq]

noncomputable def latitudeFromSlope (q : ℝ) : ℝ := q / Real.sqrt (1 + q ^ 2)

lemma latitudeFromSlope_bounds (q : ℝ) (hq : 0 < q) :
    0 < latitudeFromSlope q ∧ latitudeFromSlope q < 1 := by
  have hden : 0 < Real.sqrt (1 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + q ^ 2 by positivity)
  constructor
  · exact div_pos hq hden
  · apply (div_lt_one hden).mpr
    nlinarith

lemma latitudeFromSlope_complement (q : ℝ) :
    Real.sqrt (1 - latitudeFromSlope q ^ 2) = 1 / Real.sqrt (1 + q ^ 2) := by
  have hden : 0 < 1 + q ^ 2 := by positivity
  have hs : 1 - latitudeFromSlope q ^ 2 = 1 / (1 + q ^ 2) := by
    rw [latitudeFromSlope, div_pow, Real.sq_sqrt hden.le]
    field_simp
    ring
  apply (Real.sqrt_eq_iff_eq_sq (by rw [hs]; positivity) (by positivity)).mpr
  rw [hs, div_pow, one_pow, Real.sq_sqrt hden.le]

end Reflection

namespace FourLines

lemma fourRows_zero_eq_reflection (p d : ℝ) :
    fourRows 0 p d = Reflection.rows (Reflection.latitudeFromSlope (p * d))
      (Reflection.latitudeFromSlope d) := by
  simp only [Reflection.rows, Reflection.latitudeFromSlope_complement]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourRows, circleRow, Reflection.latitudeFromSlope, neg_div]

lemma convergence_fourRows_zero (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : FixedPoints.GC4.IsLegalOrbit R) (p d : ℝ) (hp : 1 < p) (hd : 0 < d)
    (hY : FixedPoints.GC4.AreGramVectors (R 0) (fourRows 0 p d)) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  rw [fourRows_zero_eq_reflection] at hY
  exact Reflection.convergence_of_reflection R hR _ _
    (Reflection.latitudeFromSlope_bounds (p * d) (mul_pos (by linarith) hd))
    (Reflection.latitudeFromSlope_bounds d hd) hY

end FourLines

lemma gram_permute (R : Matrix (Fin 4) (Fin 4) ℝ)
    (X : Matrix (Fin 4) (Fin 2) ℝ) (hX : AreGramVectors R X)
    (π : Equiv.Perm (Fin 4)) :
    AreGramVectors (R.submatrix π π) (X.submatrix π id) := by
  constructor
  · rw [hX.1]
    ext i j
    rfl
  · intro i
    exact hX.2 (π i)


lemma convergence_of_four_lines_initial
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank = 2) (X : Matrix (Fin 4) (Fin 2) ℝ)
    (hX : AreGramVectors (R 0) X)
    (hdist : ∀ i j, i ≠ j → Submodule.span ℝ {X i} ≠ Submodule.span ℝ {X j})
    (hsep : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < X i ⬝ᵥ u) :
    ∃ L ∈ FixedPointSet 4, Tendsto R atTop (nhds L) := by
  obtain ⟨π,p,z,d,hp,hd,hY⟩ := four_lines_initial_fourRows (R 0) X hX hdist hsep
  let Q : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun n => (R n).submatrix π π
  have hQ : IsLegalOrbit Q := legal_permute R hR π
  have hQr (n : ℕ) : (Q n).rank = 2 := by
    dsimp [Q]
    rw [Matrix.rank_submatrix, hr]
  have hlim : ∃ L, Tendsto Q atTop (nhds L) := by
    rcases lt_trichotomy z 0 with hz | hz | hz
    · obtain ⟨L,_,hL⟩ := fourRows_negative_skew_converges Q hQ hQr z p d hp hz hd hY
      exact ⟨L,hL⟩
    · subst z
      exact FourLines.convergence_fourRows_zero Q hQ p d hp hd hY
    · obtain ⟨L,_,hL⟩ := fourRows_positive_skew_converges Q hQ hQr z p d hp hz hd hY
      exact ⟨L,hL⟩
  obtain ⟨L,hL⟩ := hlim
  exact convergence_of_permuted R hR π L hL

-- IDENTICAL-NEW-BEGIN
set_option maxHeartbeats 400000

lemma surrounding_parameters (x y z t : ℝ)
    (hv : x^2+y^2=1) (hw : z^2+t^2=1)
    (hy : 0 < y) (ht : t < 0) (hcross : 0 < x*t-y*z) :
    ∃ r c s τ : ℝ, 0 < r ∧ r < c ∧ c ≤ 1 ∧ 0 < τ ∧
      c^2+s^2=1 ∧ r^2+τ^2=1 ∧
      x=-r*c-τ*s ∧ y=-r*s+τ*c ∧ z=-r*c+τ*s ∧ t=-r*s-τ*c := by
  let k := x*z+y*t
  let D := x*t-y*z
  have hD : 0 < D := hcross
  have hid : D^2+k^2=1 := by
    calc
      _ = (x^2+y^2)*(z^2+t^2) := by dsimp [D,k]; ring
      _ = 1 := by rw [hv,hw]; norm_num
  have hklo : -1 < k := by nlinarith only [hid, sq_pos_of_pos hD]
  have hkhi : k < 1 := by nlinarith only [hid, sq_pos_of_pos hD]
  let r := Real.sqrt ((1+k)/2)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hrsq : r^2=(1+k)/2 := Real.sq_sqrt (by linarith)
  have hk : 1+k=2*r^2 := by linarith
  have hcrosssum : D*(y-t)=-(x+z)*(1-k) := by
    dsimp [D,k]
    linear_combination -x*hw-z*hv
  have hxz : x+z < 0 := by
    have hpos : 0 < D*(y-t) := mul_pos hD (by linarith)
    by_contra hn
    have : 0 ≤ (x+z)*(1-k) := mul_nonneg (by linarith) (by linarith)
    linarith
  let c := -(x+z)/(2*r)
  let s := -(y+t)/(2*r)
  let τ := D/(2*r)
  have hcpos : 0 < c := div_pos (by linarith) (by positivity)
  have hτpos : 0 < τ := div_pos hD (by positivity)
  have hsum : (x+z)^2+(y+t)^2=4*r^2 := by
    dsimp [k] at hrsq
    nlinarith only [hv, hw, hrsq]
  have hcs : c^2+s^2=1 := by
    dsimp [c,s]
    field_simp [hr.ne']
    nlinarith only [hsum]
  have hrt : r^2+τ^2=1 := by
    have hi := hid
    rw [show k=2*r^2-1 by linarith] at hi
    dsimp [τ]
    field_simp [hr.ne']
    nlinarith only [hi]
  have hprod : (x+z)^2-(1+k)^2=-2*(1+k)*y*t := by
    dsimp [k]
    linear_combination (1-z^2)*hv+y^2*hw
  have hcrsq : c^2-r^2=-y*t := by
    rw [hk] at hprod
    dsimp [c]
    field_simp [hr.ne']
    nlinarith only [hprod]
  have hrc : r < c := by
    have hyt : y*t < 0 := mul_neg_of_pos_of_neg hy ht
    nlinarith only [hcrsq, hyt, hr, hcpos]
  have hc1 : c ≤ 1 := by nlinarith only [hcs, sq_nonneg s, hcpos]
  have hDx : D*(y+t)=(x-z)*(1+k) := by
    dsimp [D,k]
    linear_combination x*hw-z*hv
  have hDy : D*(x+z)=-(y-t)*(1+k) := by
    dsimp [D,k]
    linear_combination t*hv-y*hw
  rw [hk] at hDx hDy
  refine ⟨r,c,s,τ,hr,hrc,hc1,hτpos,hcs,hrt,?_,?_,?_,?_⟩
  · dsimp [c,s,τ]
    field_simp [hr.ne']
    nlinarith only [hDx]
  · dsimp [c,s,τ]
    field_simp [hr.ne']
    nlinarith only [hDy]
  · dsimp [c,s,τ]
    field_simp [hr.ne']
    nlinarith only [hDx]
  · dsimp [c,s,τ]
    field_simp [hr.ne']
    nlinarith only [hDy]


lemma identical_pair_cotangent_midpoint (r c s τ : ℝ)
    (hcs : c^2+s^2=1) (hrt : r^2+τ^2=1)
    (hy : -r*s+τ*c ≠ 0) (ht : -r*s-τ*c ≠ 0)
    (hcr : c^2-r^2 ≠ 0) :
    (((-r*c-τ*s)/(-r*s+τ*c))+((-r*c+τ*s)/(-r*s-τ*c)))/2 =
      -s*c/(c^2-r^2) := by
  have hp : (-r*s+τ*c)*(-r*s-τ*c)=r^2-c^2 := by
    linear_combination r^2*hcs-c^2*hrt
  have hn : (-r*c-τ*s)*(-r*s-τ*c)+(-r*s+τ*c)*(-r*c+τ*s)=2*s*c := by
    linear_combination 2*s*c*hrt
  rw [div_add_div _ _ hy ht, hp, hn]
  have hrc : r^2-c^2 ≠ 0 := by intro h; apply hcr; linarith only [h]
  field_simp [hcr,hrc]
  ring

lemma identical_pair_scatter_sqrt_det (r c s τ : ℝ)
    (hcs : c^2+s^2=1) (hrt : r^2+τ^2=1)
    (hr : 0 < r) (hrc : r < c) :
    Real.sqrt ((gramScatter (identicalPairRows r c s τ)).det) =
      Real.sqrt 2*Real.sqrt (1-r^2)*(c+r) := by
  have hc : 0 < c := lt_trans hr hrc
  have hrr : 0 ≤ 1-r^2 := by nlinarith only [hrt, sq_nonneg τ]
  have heq : (gramScatter (identicalPairRows r c s τ)).det =
      (Real.sqrt 2*Real.sqrt (1-r^2)*(c+r))^2 := by
    rw [identical_pair_scatter_det r c s τ hcs, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt hrr]
    rw [show τ^2=1-r^2 by linarith only [hrt]]
  rw [heq, Real.sqrt_sq (by positivity)]

noncomputable def identicalStateRows (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1,0;1,0;v 0,v 1;v 2,v 3]

noncomputable def identicalMidpoint (v : Fin 4 → ℝ) : ℝ := (v 0/v 1+v 2/v 3)/2

lemma identical_midpoint_uniform_growth (v : Fin 4 → ℝ)
    (hv : (v 0)^2+(v 1)^2=1) (hw : (v 2)^2+(v 3)^2=1)
    (hy : 0 < v 1) (ht : v 3 < 0) (hcross : 0 < v 0*v 3-v 1*v 2) :
    let S := gramScatter (identicalStateRows v)
    (32/(9*Real.sqrt 6))^2*(identicalMidpoint v)^2 ≤
      ((S 0 0*identicalMidpoint v+S 0 1)/Real.sqrt S.det)^2 := by
  obtain ⟨r,c,s,τ,hr,hrc,hc,hτ,hcs,hrt,hx,hyc,hz,htc⟩ :=
    surrounding_parameters (v 0) (v 1) (v 2) (v 3) hv hw hy ht hcross
  have hX : identicalStateRows v=identicalPairRows r c s τ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [identicalStateRows, identicalPairRows, hx,hyc,hz,htc]
  have hc0 : 0 < c := lt_trans hr hrc
  have hcr : c^2-r^2 ≠ 0 := by nlinarith only [hr, hrc]
  have hm : identicalMidpoint v = -s*c/(c^2-r^2) := by
    dsimp [identicalMidpoint]
    rw [hx,hyc,hz,htc]
    exact identical_pair_cotangent_midpoint r c s τ hcs hrt
      (by rw [← hyc]; exact hy.ne') (by rw [← htc]; exact ht.ne) hcr
  have hτsq : τ^2=1-r^2 := by linarith
  have hnum := identical_pair_midpoint_expansion_identity r c s hcs hc0.ne' hcr
  have hg := identical_pair_uniform_expansion r c hr hrc hc
  have hK := three_line_uniform_constant_gt_one
  have hg2 : (32/(9*Real.sqrt 6))^2 ≤
      ((r*(c+r^2/c)+3*r^4-4*r^2+3)/(Real.sqrt 2*Real.sqrt (1-r^2)*(c+r)))^2 := by
    exact pow_le_pow_left₀ (by linarith only [hK]) hg 2
  dsimp only
  rw [hX, identical_pair_scatter_sqrt_det r c s τ hcs hrt hr hrc,
    identical_pair_scatter, hm]
  change (32/(9*Real.sqrt 6))^2*(-s*c/(c^2-r^2))^2 ≤
    ((((1+r*c)^2+2*τ^2*s^2)*(-s*c/(c^2-r^2))+
      (r*s*(1+r*c)-2*τ^2*s*c))/(Real.sqrt 2*Real.sqrt (1-r^2)*(c+r)))^2
  rw [hτsq, hnum]
  calc
    _ ≤ ((r*(c+r^2/c)+3*r^4-4*r^2+3)/(Real.sqrt 2*Real.sqrt (1-r^2)*(c+r)))^2 *
        (-s*c/(c^2-r^2))^2 := mul_le_mul_of_nonneg_right hg2 (sq_nonneg _)
    _ = _ := by ring


lemma identical_state_scatter (v : Fin 4 → ℝ) :
    gramScatter (identicalStateRows v) =
      !![2+(v 0)^2+(v 2)^2-(2+v 0+v 2)^2/4,
         v 0*v 1+v 2*v 3-(2+v 0+v 2)*(v 1+v 3)/4;
         v 0*v 1+v 2*v 3-(2+v 0+v 2)*(v 1+v 3)/4,
         (v 1)^2+(v 3)^2-(v 1+v 3)^2/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gramScatter, identicalStateRows, H, onesMat, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> ring

noncomputable def identicalStateFactor (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let S := gramScatter (identicalStateRows v)
  !![S 0 0,0;S 0 1,Real.sqrt (S 0 0*S 1 1-(S 0 1)^2)]

noncomputable def identicalStateStep (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let Y := rownorm (identicalStateRows v * identicalStateFactor v)
  ![Y 2 0,Y 2 1,Y 3 0,Y 3 1]

lemma identical_state_det (v : Fin 4 → ℝ) :
    (gramScatter (identicalStateRows v)).det =
      gramScatter (identicalStateRows v) 0 0*gramScatter (identicalStateRows v) 1 1-
      (gramScatter (identicalStateRows v) 0 1)^2 := by
  rw [identical_state_scatter]
  simp [Matrix.det_fin_two, pow_two]

lemma identical_state_step_rows (v : Fin 4 → ℝ)
    (ha : 0 < gramScatter (identicalStateRows v) 0 0) :
    identicalStateRows (identicalStateStep v) =
      rownorm (identicalStateRows v*identicalStateFactor v) := by
  have hs : Real.sqrt ((gramScatter (identicalStateRows v) 0 0)^2)=
      gramScatter (identicalStateRows v) 0 0 := Real.sqrt_sq ha.le
  dsimp only [identicalStateRows] at hs ha
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [identicalStateRows, identicalStateStep, identicalStateFactor, rownorm,
      Matrix.mul_apply, Fin.sum_univ_succ, hs, ha.ne']

lemma identical_state_step_gram (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : NaturalDomain R) (v : Fin 4 → ℝ) (hY : AreGramVectors R (identicalStateRows v))
    (hr : (pearson R).rank=2) :
    AreGramVectors (pearson R) (identicalStateRows (identicalStateStep v)) := by
  have hpos := scatter_posDef_of_next_rank_two R _ hY hr
  rw [identical_state_step_rows v hpos.diag_pos]
  let S := gramScatter (identicalStateRows v)
  have hS : S=!![S 0 0,S 0 1;S 0 1,S 1 1] := by
    dsimp only [S]
    rw [identical_state_scatter]
    rfl
  have hd : 0 < S 0 0*S 1 1-(S 0 1)^2 := by
    have h := hpos.det_pos
    rwa [identical_state_det] at h
  apply rownorm_update_of_scaled_scatter R hR _ hY _ (S 0 0) hpos.diag_pos
  change identicalStateFactor v*(identicalStateFactor v)ᵀ=S 0 0 • S
  conv_rhs => rw [hS]
  exact triangular_factor_covariance _ _ _ hd.le

lemma triangular_cross_update {m : ℕ} (X : Matrix (Fin m) (Fin 2) ℝ)
    (i j : Fin m) (a b d : ℝ) :
    let A := X*!![a,0;b,Real.sqrt d]
    planarCross (rownorm A i) (rownorm A j) =
      a*Real.sqrt d*planarCross (X i) (X j) /
      (Real.sqrt (∑ k, A i k^2)*Real.sqrt (∑ k, A j k^2)) := by
  dsimp only [planarCross, rownorm, Matrix.of_apply]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]
  congr 1
  simp [Matrix.mul_apply, Fin.sum_univ_succ]
  ring

lemma triangular_row_sq_pos {m : ℕ} (X : Matrix (Fin m) (Fin 2) ℝ)
    (i : Fin m) (a b d : ℝ) (hd : 0 < d) (hy : X i 1 ≠ 0) :
    0 < ∑ k, (X*!![a,0;b,Real.sqrt d]) i k^2 := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  simp [Matrix.mul_apply, Fin.sum_univ_succ]
  nlinarith only [sq_pos_of_ne_zero (mul_ne_zero hy hs), sq_nonneg (X i 0*a+X i 1*b)]

lemma identical_state_step_surrounding (v : Fin 4 → ℝ)
    (ha : 0 < gramScatter (identicalStateRows v) 0 0)
    (hd : 0 < (gramScatter (identicalStateRows v)).det)
    (hy : 0 < v 1) (ht : v 3 < 0) (hc : 0 < v 0*v 3-v 1*v 2) :
    0 < identicalStateStep v 1 ∧ identicalStateStep v 3 < 0 ∧
      0 < identicalStateStep v 0*identicalStateStep v 3-
        identicalStateStep v 1*identicalStateStep v 2 := by
  let S := gramScatter (identicalStateRows v)
  let d := S 0 0*S 1 1-(S 0 1)^2
  have hdpos : 0 < d := by simpa only [identical_state_det] using hd
  let A := identicalStateRows v*identicalStateFactor v
  have h2 : 0 < Real.sqrt (∑ k, A 2 k^2) :=
    Real.sqrt_pos.2 (triangular_row_sq_pos (identicalStateRows v) 2 _ _ _ hdpos hy.ne')
  have h3 : 0 < Real.sqrt (∑ k, A 3 k^2) :=
    Real.sqrt_pos.2 (triangular_row_sq_pos (identicalStateRows v) 3 _ _ _ hdpos ht.ne)
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  have hy' : 0 < identicalStateStep v 1 := by
    change 0 < A 2 1/Real.sqrt (∑ k, A 2 k^2)
    apply div_pos _ h2
    change 0 < (identicalStateRows v*!![S 0 0,0;S 0 1,Real.sqrt d]) 2 1
    simpa [identicalStateRows, Matrix.mul_apply, Fin.sum_univ_succ] using mul_pos hy hs
  have ht' : identicalStateStep v 3 < 0 := by
    change A 3 1/Real.sqrt (∑ k, A 3 k^2) < 0
    apply div_neg_of_neg_of_pos _ h3
    change (identicalStateRows v*!![S 0 0,0;S 0 1,Real.sqrt d]) 3 1 < 0
    simpa [identicalStateRows, Matrix.mul_apply, Fin.sum_univ_succ] using mul_neg_of_neg_of_pos ht hs
  refine ⟨hy',ht',?_⟩
  have heq := triangular_cross_update (identicalStateRows v) 2 3 (S 0 0) (S 0 1) d
  change 0 < planarCross (rownorm A 2) (rownorm A 3)
  change planarCross (rownorm A 2) (rownorm A 3) = _ at heq
  rw [heq]
  exact div_pos (mul_pos (mul_pos ha hs) hc) (mul_pos h2 h3)

lemma identical_state_step_midpoint (v : Fin 4 → ℝ)
    (hd : 0 < (gramScatter (identicalStateRows v)).det)
    (hy : v 1 ≠ 0) (ht : v 3 ≠ 0) :
    let S := gramScatter (identicalStateRows v)
    identicalMidpoint (identicalStateStep v) =
      (S 0 0*identicalMidpoint v+S 0 1)/Real.sqrt S.det := by
  let S := gramScatter (identicalStateRows v)
  have hd' : 0 < S 0 0*S 1 1-(S 0 1)^2 := by simpa only [identical_state_det] using hd
  have hu := triangular_cotangent_update (identicalStateRows v) 2
    (S 0 0) (S 0 1) _ hd' hy
  have hw := triangular_cotangent_update (identicalStateRows v) 3
    (S 0 0) (S 0 1) _ hd' ht
  dsimp only [identicalMidpoint, identicalStateStep, identicalStateFactor]
  change ((rownorm (identicalStateRows v*!![S 0 0,0;S 0 1,Real.sqrt (S 0 0*S 1 1-(S 0 1)^2)]) 2 0 /
      rownorm (identicalStateRows v*!![S 0 0,0;S 0 1,Real.sqrt (S 0 0*S 1 1-(S 0 1)^2)]) 2 1 +
      rownorm (identicalStateRows v*!![S 0 0,0;S 0 1,Real.sqrt (S 0 0*S 1 1-(S 0 1)^2)]) 3 0 /
      rownorm (identicalStateRows v*!![S 0 0,0;S 0 1,Real.sqrt (S 0 0*S 1 1-(S 0 1)^2)]) 3 1)/2) = _
  rw [hu,hw,identical_state_det]
  change (((S 0 0*(v 0/v 1)+S 0 1)/Real.sqrt (S 0 0*S 1 1-(S 0 1)^2)+
      (S 0 0*(v 2/v 3)+S 0 1)/Real.sqrt (S 0 0*S 1 1-(S 0 1)^2))/2) =
    (S 0 0*((v 0/v 1+v 2/v 3)/2)+S 0 1)/Real.sqrt (S 0 0*S 1 1-(S 0 1)^2)
  ring


lemma identical_orbit_midpoint_diverges
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank=2) (v₀ : Fin 4 → ℝ)
    (hY₀ : AreGramVectors (R 0) (identicalStateRows v₀))
    (hy₀ : 0 < v₀ 1) (ht₀ : v₀ 3 < 0) (hc₀ : 0 < v₀ 0*v₀ 3-v₀ 1*v₀ 2)
    (hm₀ : identicalMidpoint v₀ ≠ 0) :
    ∃ v : ℕ → Fin 4 → ℝ, v 0=v₀ ∧
      (∀ n, AreGramVectors (R n) (identicalStateRows (v n))) ∧
      (∀ n, 0 < v n 1 ∧ v n 3 < 0 ∧ 0 < v n 0*v n 3-v n 1*v n 2) ∧
      Tendsto (fun n => (identicalMidpoint (v n))^2) atTop atTop := by
  let v : ℕ → Fin 4 → ℝ := fun n => (identicalStateStep^[n]) v₀
  have hv₀ : v 0=v₀ := rfl
  have hvnext : ∀ n, v (n+1)=identicalStateStep (v n) := by
    intro n
    exact Function.iterate_succ_apply' _ _ _
  have hY : ∀ n, AreGramVectors (R n) (identicalStateRows (v n)) := by
    intro n
    induction n with
    | zero => exact hY₀
    | succ n ih =>
      rw [hR.2,hvnext]
      exact identical_state_step_gram _ (hR.1 n) _ ih (by rw [← hR.2]; exact hr _)
  have hpos n : (gramScatter (identicalStateRows (v n))).PosDef :=
    scatter_posDef_of_next_rank_two _ _ (hY n) (by rw [← hR.2]; exact hr _)
  have hsur : ∀ n, 0 < v n 1 ∧ v n 3 < 0 ∧ 0 < v n 0*v n 3-v n 1*v n 2 := by
    intro n
    induction n with
    | zero => exact ⟨hy₀,ht₀,hc₀⟩
    | succ n ih =>
      rw [hvnext]
      exact identical_state_step_surrounding _ (hpos n).diag_pos (hpos n).det_pos ih.1 ih.2.1 ih.2.2
  refine ⟨v,hv₀,hY,hsur,?_⟩
  have hK := three_line_uniform_constant_gt_one
  apply positive_geometric_growth_tendsto (fun n => (identicalMidpoint (v n))^2)
    ((32/(9*Real.sqrt 6))^2) (sq_pos_of_ne_zero hm₀)
    (by nlinarith only [hK])
  intro n
  have hvunit : (v n 0)^2+(v n 1)^2=1 := by
    simpa [identicalStateRows, Fin.sum_univ_succ] using (hY n).2 2
  have hwunit : (v n 2)^2+(v n 3)^2=1 := by
    simpa [identicalStateRows, Fin.sum_univ_succ] using (hY n).2 3
  rw [hvnext,identical_state_step_midpoint _ (hpos n).det_pos (hsur n).1.ne' (hsur n).2.1.ne]
  exact identical_midpoint_uniform_growth _ hvunit hwunit (hsur n).1 (hsur n).2.1 (hsur n).2.2

lemma midpoint_sq_gram_formula (x y z t : ℝ)
    (hv : x^2+y^2=1) (hw : z^2+t^2=1) (hy : y ≠ 0) (ht : t ≠ 0) :
    ((x/y+z/t)/2)^2 =
      (x^2+z^2-4*x^2*z^2+2*x*z*(x*z+y*t))/(4*(1-x^2)*(1-z^2)) := by
  have hxy : 1-x^2=y^2 := by linarith only [hv]
  have hzt : 1-z^2=t^2 := by linarith only [hw]
  rw [hxy,hzt]
  field_simp [hy,ht]
  linear_combination 4*x^2*hw+4*z^2*hv

lemma identical_midpoint_gram_invariant (R : Matrix (Fin 4) (Fin 4) ℝ)
    (v : Fin 4 → ℝ) (hY : AreGramVectors R (identicalStateRows v))
    (hy : v 1 ≠ 0) (ht : v 3 ≠ 0) :
    (identicalMidpoint v)^2 =
      ((R 0 2)^2+(R 0 3)^2-4*(R 0 2)^2*(R 0 3)^2+2*(R 0 2)*(R 0 3)*(R 2 3)) /
      (4*(1-(R 0 2)^2)*(1-(R 0 3)^2)) := by
  have hv : (v 0)^2+(v 1)^2=1 := by
    simpa [identicalStateRows,Fin.sum_univ_succ] using hY.2 2
  have hw : (v 2)^2+(v 3)^2=1 := by
    simpa [identicalStateRows,Fin.sum_univ_succ] using hY.2 3
  rw [hY.1]
  simpa [identicalStateRows, Matrix.mul_apply, Fin.sum_univ_succ, identicalMidpoint] using
    midpoint_sq_gram_formula _ _ _ _ hv hw hy ht

noncomputable def identicalGramInvariant (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ((M 0 2)^2+(M 0 3)^2-4*(M 0 2)^2*(M 0 3)^2+2*(M 0 2)*(M 0 3)*(M 2 3)) /
      (4*(1-(M 0 2)^2)*(1-(M 0 3)^2))

lemma identical_invariant_cluster_collapse
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hdiv : Tendsto (fun n => identicalGramInvariant (R n)) atTop atTop)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L ∈ clusterSet R) :
    (L 0 2)^2=1 ∨ (L 0 3)^2=1 := by
  have hc : MapClusterPt L atTop R :=
    mapClusterPt_atTop_iff_forall_mem_closure.2 (Set.mem_iInter.mp hL)
  letI : FirstCountableTopology (Matrix (Fin 4) (Fin 4) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 4 → ℝ))
  obtain ⟨φ,hφ,hlim⟩ := hc.tendsto_subseq
  by_contra hn
  push_neg at hn
  have hden : 4*(1-(L 0 2)^2)*(1-(L 0 3)^2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by intro h; apply hn.1; linarith))
      (by intro h; apply hn.2; linarith)
  have hcont : ContinuousAt identicalGramInvariant L := by
    unfold identicalGramInvariant
    fun_prop (disch := exact hden)
  exact not_tendsto_nhds_of_tendsto_atTop (hdiv.comp hφ.tendsto_atTop) _ (hcont.tendsto.comp hlim)

lemma convergence_of_identical_surrounding_initial
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank=2) (v₀ : Fin 4 → ℝ)
    (hY₀ : AreGramVectors (R 0) (identicalStateRows v₀))
    (hy₀ : 0 < v₀ 1) (ht₀ : v₀ 3 < 0) (hc₀ : 0 < v₀ 0*v₀ 3-v₀ 1*v₀ 2)
    (hm₀ : identicalMidpoint v₀ ≠ 0) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  obtain ⟨v,_,hY,hsur,hlim⟩ := identical_orbit_midpoint_diverges R hR hr v₀ hY₀ hy₀ ht₀ hc₀ hm₀
  have hdiv : Tendsto (fun n => identicalGramInvariant (R n)) atTop atTop := by
    have heq : (fun n => (identicalMidpoint (v n))^2) =
        (fun n => identicalGramInvariant (R n)) := by
      funext n
      exact identical_midpoint_gram_invariant _ _ (hY n) (hsur n).1.ne' (hsur n).2.1.ne
    rwa [← heq]
  have hp : ∀ n, R n 0 1=1 := by
    intro n
    rw [(hY n).1]
    simp [identicalStateRows, Matrix.mul_apply, Fin.sum_univ_succ]
  apply FixedPoints.GC4.boundary_principle R hR hr
  intro L hL
  obtain ⟨Y,hY⟩ := cluster_planar R hR (fun n => (hr n).le) L hL
  have h01 : (L 0 1)^2=1 := by
    rw [cluster_entry_eq_of_all R L hL 0 1 1 hp]
    norm_num
  obtain ⟨ℓ₁,ℓ₂,h₁,h₂,hall⟩ := opposite_collapsed_two_lines L Y hY h01
    (identical_invariant_cluster_collapse R hdiv L hL)
  exact ⟨Y,ℓ₁,ℓ₂,hY,h₁,h₂,hall⟩


-- IDENTICALINITIAL-BEGIN
lemma gram_right_orthogonal {n : ℕ}
    (R : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin n) ℝ)
    (hY : AreGramVectors R Y) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q * Qᵀ = 1) :
    AreGramVectors R (Y * Q) := by
  have hGram : (Y * Q) * (Y * Q)ᵀ = R := by
    calc
      _ = Y * (Q * Qᵀ) * Yᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R := by rw [hQ]; simpa only [Matrix.mul_one] using hY.1.symm
  refine ⟨hGram.symm, ?_⟩
  intro i
  have hi := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i) hGram
  have hdiag : R i i = 1 := by
    rw [hY.1]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hY.2 i
  rw [hdiag] at hi
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hi

lemma no_separator_right_mul {n : ℕ}
    (Y : Matrix (Fin 4) (Fin n) ℝ)
    (hsep : ¬ ∃ u : Fin n → ℝ, ∀ i, 0 < Y i ⬝ᵥ u)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ¬ ∃ u : Fin n → ℝ, ∀ i, 0 < (Y * Q) i ⬝ᵥ u := by
  rintro ⟨u, hu⟩
  apply hsep
  refine ⟨Q *ᵥ u, ?_⟩
  intro i
  simpa only [Matrix.mul_apply_eq_vecMul, Matrix.dotProduct_mulVec] using hu i

lemma identical_pair_rotated_coordinates
    (R : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : AreGramVectors R Y) (heq : Y 1 = Y 0)
    (h02 : planarCross (Y 0) (Y 2) ≠ 0) (h03 : planarCross (Y 0) (Y 3) ≠ 0)
    (h23 : planarCross (Y 2) (Y 3) ≠ 0)
    (hsep : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < Y i ⬝ᵥ u) :
    ∃ v : Fin 4 → ℝ, AreGramVectors R (identicalStateRows v) ∧
      v 1 ≠ 0 ∧ v 3 ≠ 0 ∧ v 0 * v 3 - v 1 * v 2 ≠ 0 ∧
      ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < identicalStateRows v i ⬝ᵥ u := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![Y 0 0, -Y 0 1; Y 0 1, Y 0 0]
  let A := Y * Q
  have hu : (Y 0 0)^2 + (Y 0 1)^2 = 1 := by
    simpa [Fin.sum_univ_succ] using hY.2 0
  have hQ : Q * Qᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> nlinarith [hu]
  have hA : AreGramVectors R A := gram_right_orthogonal R Y hY Q hQ
  have hA0 : A 0 = ![1, 0] := by
    ext j
    fin_cases j <;> simp [A, Q, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith [hu]
  have hA1 : A 1 = ![1, 0] := by
    calc
      A 1 = Y 1 ᵥ* Q := rfl
      _ = Y 0 ᵥ* Q := by rw [heq]
      _ = ![1, 0] := hA0
  let v : Fin 4 → ℝ := ![A 2 0, A 2 1, A 3 0, A 3 1]
  have hshape : identicalStateRows v = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [identicalStateRows, v, hA0, hA1]
  have hy : v 1 = planarCross (Y 0) (Y 2) := by
    simp [v, A, Q, Matrix.mul_apply, Fin.sum_univ_succ, planarCross]
    ring
  have ht : v 3 = planarCross (Y 0) (Y 3) := by
    simp [v, A, Q, Matrix.mul_apply, Fin.sum_univ_succ, planarCross]
    ring
  have hc : v 0 * v 3 - v 1 * v 2 = planarCross (Y 2) (Y 3) := by
    simp [v, A, Q, Matrix.mul_apply, Fin.sum_univ_succ, planarCross]
    linear_combination (Y 2 0 * Y 3 1 - Y 2 1 * Y 3 0) * hu
  refine ⟨v, hshape.symm ▸ hA, by rwa [hy], by rwa [ht], by rwa [hc], ?_⟩
  rw [hshape]
  exact no_separator_right_mul Y hsep Q

lemma identical_surrounding_signs (v : Fin 4 → ℝ) (hy : 0 < v 1)
    (ht : v 3 ≠ 0) (hcross : v 0 * v 3 - v 1 * v 2 ≠ 0)
    (hsep : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < identicalStateRows v i ⬝ᵥ u) :
    v 3 < 0 ∧ 0 < v 0 * v 3 - v 1 * v 2 := by
  have htneg : v 3 < 0 := by
    by_contra! hnonneg
    have htpos : 0 < v 3 := lt_of_le_of_ne hnonneg (Ne.symm ht)
    obtain ⟨s, t, hs, _, h0, h1⟩ := separator_of_positive_second (v 0) (v 1) (v 2) (v 3) hy htpos
    apply hsep
    refine ⟨![s, t], ?_⟩
    intro i
    fin_cases i <;> norm_num [identicalStateRows, dotProduct, Fin.sum_univ_two]
    · exact hs
    · exact hs
    · exact h0
    · exact h1
  refine ⟨htneg, ?_⟩
  by_contra! hnonpos
  have hcneg : v 0 * v 3 - v 1 * v 2 < 0 := lt_of_le_of_ne hnonpos hcross
  apply hsep
  refine ⟨![v 1 - v 3, v 2 - v 0], ?_⟩
  intro i
  fin_cases i <;> norm_num [identicalStateRows, dotProduct, Fin.sum_univ_two] <;> nlinarith

lemma identical_pair_canonical_coordinates
    (R : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : AreGramVectors R Y) (heq : Y 1 = Y 0)
    (h02 : planarCross (Y 0) (Y 2) ≠ 0) (h03 : planarCross (Y 0) (Y 3) ≠ 0)
    (h23 : planarCross (Y 2) (Y 3) ≠ 0)
    (hsep : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < Y i ⬝ᵥ u) :
    ∃ v : Fin 4 → ℝ, AreGramVectors R (identicalStateRows v) ∧
      0 < v 1 ∧ v 3 < 0 ∧ 0 < v 0 * v 3 - v 1 * v 2 := by
  obtain ⟨v, hv, hy, ht, hc, hvs⟩ := identical_pair_rotated_coordinates R Y hY heq h02 h03 h23 hsep
  rcases lt_or_gt_of_ne hy with hyneg | hypos
  · let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let w : Fin 4 → ℝ := ![v 0, -v 1, v 2, -v 3]
    have hQ : Q * Qᵀ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have hshape : identicalStateRows w = identicalStateRows v * Q := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [identicalStateRows, w, Q, Matrix.mul_apply, Fin.sum_univ_two]
    have hw : AreGramVectors R (identicalStateRows w) := by
      rw [hshape]
      exact gram_right_orthogonal R (identicalStateRows v) hv Q hQ
    have hws : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < identicalStateRows w i ⬝ᵥ u := by
      rw [hshape]
      exact no_separator_right_mul (identicalStateRows v) hvs Q
    have hwy : 0 < w 1 := by simpa [w] using neg_pos.mpr hyneg
    have hwt : w 3 ≠ 0 := by simpa [w] using ht
    have hwc : w 0 * w 3 - w 1 * w 2 ≠ 0 := by
      dsimp [w]
      intro hz
      apply hc
      nlinarith only [hz]
    obtain ⟨hwtneg, hwcpos⟩ := identical_surrounding_signs w hwy hwt hwc hws
    exact ⟨w, hw, hwy, hwtneg, hwcpos⟩
  · obtain ⟨htneg, hcpos⟩ := identical_surrounding_signs v hypos ht hc hvs
    exact ⟨v, hv, hypos, htneg, hcpos⟩

lemma identical_midpoint_zero_coordinates (v : Fin 4 → ℝ)
    (hx : (v 0)^2 + (v 1)^2 = 1) (hz : (v 2)^2 + (v 3)^2 = 1)
    (hy : 0 < v 1) (ht : v 3 < 0) (hcross : 0 < v 0 * v 3 - v 1 * v 2)
    (hm : identicalMidpoint v = 0) : v 2 = v 0 ∧ v 3 = -v 1 ∧ v 0 < 0 := by
  have hsum : v 0 / v 1 + v 2 / v 3 = 0 := by
    dsimp [identicalMidpoint] at hm
    linarith
  have hdiv : v 0 / v 1 = (-v 2) / v 3 := by rw [neg_div]; linarith
  have hprod : v 0 * v 3 = -(v 2 * v 1) := by
    have h := (div_eq_div_iff hy.ne' ht.ne).mp hdiv
    nlinarith only [h]
  have hsquares : (v 1)^2 = (v 3)^2 := by
    have hq := congrArg (fun a : ℝ => a ^ 2) hprod
    have hxu := congrArg (fun a : ℝ => a * (v 3)^2) hx
    have hzu := congrArg (fun a : ℝ => a * (v 1)^2) hz
    nlinarith only [hq, hxu, hzu]
  have hneg : v 3 = -v 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquares with h | h
    · linarith
    · linarith
  have hfirst : v 2 = v 0 := by
    apply mul_right_cancel₀ hy.ne'
    rw [hneg] at hprod
    nlinarith only [hprod]
  refine ⟨hfirst, hneg, ?_⟩
  rw [hfirst, hneg] at hcross
  by_contra! hnonneg
  have h := mul_nonneg hnonneg hy.le
  nlinarith

lemma identical_midpoint_zero_reflection
    (R : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ)
    (hY : AreGramVectors R (identicalStateRows v))
    (hy : 0 < v 1) (ht : v 3 < 0) (hcross : 0 < v 0 * v 3 - v 1 * v 2)
    (hm : identicalMidpoint v = 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ R = reflectionGram r := by
  have hx : (v 0)^2 + (v 1)^2 = 1 := by
    simpa [identicalStateRows, Fin.sum_univ_two] using hY.2 2
  have hz : (v 2)^2 + (v 3)^2 = 1 := by
    simpa [identicalStateRows, Fin.sum_univ_two] using hY.2 3
  obtain ⟨hfirst, hneg, hxneg⟩ := identical_midpoint_zero_coordinates v hx hz hy ht hcross hm
  have hr1 : -v 0 < 1 := by nlinarith [sq_pos_of_pos hy]
  have hshape : identicalStateRows v = identicalPairRows (-v 0) 1 0 (v 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [identicalStateRows, identicalPairRows, hfirst, hneg]
  refine ⟨-v 0, neg_pos.mpr hxneg, hr1, ?_⟩
  rw [hY.1, hshape]
  exact reflection_gram (-v 0) (v 1) (by nlinarith only [hx])



theorem solution_weak :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k : ℕ, (R k).rank ≤ 2) →
  ∃ L ∈ FixedPointSet 4, Tendsto R atTop (nhds L) := by
  classical
  intro R hR hr
  by_cases hf : ∃ n, pearson (R n) = R n
  · obtain ⟨n, hn⟩ := hf
    exact ⟨R n, fixed_of_pearson (R n) (hR.1 n) hn, stationary_tail R hR n hn⟩
  · have hnrank : ∀ k, (R k).rank ≠ 1 := by
      intro k hk
      exact hf ⟨k, rank_one_stationary (R k) (hR.1 k) hk⟩
    have htwo : ∀ k, (R k).rank = 2 := by
      intro k
      have hpos := rank_positive (R k) (hR.1 k).2.1
      have hle := hr k
      have hne := hnrank k
      omega
    obtain ⟨X,hX⟩ := FixedPoints.GC4.planar_representation_rank_at_most_two
      (R 0) ⟨(hR.1 0).1,(hR.1 0).2.1⟩ (hr 0)
    by_cases hlines : ∃ L₁ L₂ : Submodule ℝ (Fin 2 → ℝ),
        IsPlanarLine L₁ ∧ IsPlanarLine L₂ ∧ ∀ i, X i ∈ L₁ ∨ X i ∈ L₂
    · obtain ⟨L₁,L₂,h₁,h₂,hall⟩ := hlines
      exact convergence_of_two_line_initial R hR htwo X hX L₁ L₂ h₁ h₂ hall
    by_cases hsep : ∃ u : Fin 2 → ℝ, ∀ i, 0 < X i ⬝ᵥ u
    · obtain ⟨u,hu⟩ := hsep
      exact convergence_of_halfplane_initial R hR htwo X hX u hu
    by_cases hdist : ∀ i j : Fin 4, i ≠ j →
        Submodule.span ℝ {X i} ≠ Submodule.span ℝ {X j}
    · exact convergence_of_four_lines_initial R hR htwo X hX hdist hsep
    obtain ⟨π,hpair,h02,h03,h23⟩ := repeated_line_permutation X hX.2 hlines hdist
    let Q : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun n => (R n).submatrix π π
    let Y : Matrix (Fin 4) (Fin 2) ℝ := X.submatrix π id
    have hQ : IsLegalOrbit Q := legal_permute R hR π
    have hY : AreGramVectors (Q 0) Y := gram_permute (R 0) X hX π
    have hQr (n : ℕ) : (Q n).rank = 2 := by
      dsimp [Q]
      rw [Matrix.rank_submatrix, htwo]
    have hc02 : planarCross (Y 0) (Y 2) ≠ 0 := h02
    have hc03 : planarCross (Y 0) (Y 3) ≠ 0 := h03
    have hc23 : planarCross (Y 2) (Y 3) ≠ 0 := h23
    rcases hpair with heq | hop
    · have hsame : Y 1 = Y 0 := heq
      have hsepY : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < Y i ⬝ᵥ u := by
        rintro ⟨u,hu⟩
        apply hsep
        refine ⟨u,?_⟩
        intro i
        simpa [Y,Matrix.submatrix_apply] using hu (π.symm i)
      obtain ⟨v,hv,hy,ht,hcross⟩ := identical_pair_canonical_coordinates
        (Q 0) Y hY hsame hc02 hc03 hc23 hsepY
      by_cases hm : identicalMidpoint v = 0
      · obtain ⟨r,hr0,hr1,hrep⟩ := identical_midpoint_zero_reflection
          (Q 0) v hv hy ht hcross hm
        obtain ⟨L,hlim⟩ := reflection_orbit_converges Q r hr0 hr1 hQ.2 hrep
        exact convergence_of_permuted R hR π L hlim
      · obtain ⟨L,hlim⟩ := convergence_of_identical_surrounding_initial
          Q hQ hQr v hv hy ht hcross hm
        exact convergence_of_permuted R hR π L hlim
    · have hopp : Y 1 = -Y 0 := hop
      obtain ⟨L,hlim⟩ := convergence_of_three_line_opposite_initial
        Q hQ hQr Y hY hopp hc02 hc03 hc23
      exact convergence_of_permuted R hR π L hlim

/-! ### The statement of the revision of 2026-11-12 (151a4ae)

`solution_weak` above is the statement this card had before that revision; `solution` below is the statement it has now. -/

lemma coupled_root_unique : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
  have h := (FixedPoints.FPC.isolating_intervals_coupled_quartic
    (Polynomial.C 33 * Polynomial.X ^ 4 - Polynomial.C 28 * Polynomial.X ^ 3 +
      Polynomial.C 166 * Polynomial.X ^ 2 - Polynomial.C 28 * Polynomial.X + Polynomial.C 1)
    rfl).2
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using h

lemma low_rank_fixed_type (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : M ∈ FixedPointSet 4) (hr : M.rank ≤ 2) :
    M ∈ SignFixed ∨ M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) ∨
      M ∈ FPC.A := by
  have hc := (FixedPoints.FPC.complete_four_dimensional_fixed_point_classification
    (by norm_num) coupled_root_unique SignFixed rfl).1
  rw [hc] at hf
  rcases hf with ((((((hA | hs) | hQ) | hW) | hT) | hU) | hV)
  · exact Or.inr (Or.inr (Or.inr hA))
  · exact Or.inl hs
  · exact Or.inr (Or.inl hQ)
  · exact Or.inr (Or.inr (Or.inl hW))
  · have ht := (FixedPoints.FPC.tetrahedral_fixed_point (by norm_num)).2.2.2.1
    have he : M = FPC.T := hT
    change FPC.T.rank = 3 at ht
    rw [he, ht] at hr
    omega
  · have ht :=
      ((FixedPoints.FPC.four_triangle_orthogonal_point_fixed_points (by norm_num)).2 M hU).1
    omega
  · have ht :=
      ((FixedPoints.FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).2 M hV).2.2.1
    omega

lemma limit_rank_le_two (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ k : ℕ, (R k).rank ≤ 2)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hlim : Tendsto R atTop (nhds L)) :
    L.rank ≤ 2 := by
  have hclosed := (FixedPoints.GC4.rank_cluster_set R hR).2.2.1.isClosed_preimage 2
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall hr)

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      (∀ k : ℕ, (R k).rank ≤ 2) →
      ∃ L ∈ FixedPointSet 4, Tendsto R atTop (nhds L) ∧
        (L ∈ GC4.SignFixed ∨ L ∈ FPC.Orb FPC.Q ∨ L ∈ FPC.Orb (FPC.W FPC.cStar) ∨ L ∈ FPC.A) := by
  intro R hR hr
  obtain ⟨L, hL, hlim⟩ := solution_weak R hR hr
  exact ⟨L, hL, hlim, low_rank_fixed_type L hL (limit_rank_le_two R hR hr L hlim)⟩

end FixedPoints.Proofs.GC4.convergence_rank_at_most_two
