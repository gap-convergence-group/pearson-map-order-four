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
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
import FixedPoints.Cards.FPC.complete_four_dimensional_fixed_point_classification
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.quadratic_transverse_estimate

open scoped InnerProductSpace

local notation "E4" => EuclideanSpace ℝ (Fin 4)
lemma dim4 : Module.finrank ℝ E4 = 4 := by simp

lemma repr_norm (b : OrthonormalBasis (Fin 4) ℝ E4) (x : E4) :
    ‖x‖ ^ 2 = ∑ i, (b.repr x i)^2 := by
  rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

lemma sym_quad (T : E4 →ₗ[ℝ] E4) (hT : T.IsSymmetric) (x : E4) :
    ⟪x, T x⟫_ℝ = ∑ i, hT.eigenvalues dim4 i *
      ((hT.eigenvectorBasis dim4).repr x i)^2 := by
  rw [← (hT.eigenvectorBasis dim4).repr.inner_map_map x (T x), PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hT.eigenvectorBasis_apply_self_apply]
  simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id_eq]
  ring

lemma sym_norm (T : E4 →ₗ[ℝ] E4) (hT : T.IsSymmetric) (x : E4) :
    ‖T x‖ ^ 2 = ∑ i, (hT.eigenvalues dim4 i)^2 *
      ((hT.eigenvectorBasis dim4).repr x i)^2 := by
  rw [repr_norm (hT.eigenvectorBasis dim4)]
  simp only [hT.eigenvectorBasis_apply_self_apply, RCLike.ofReal_real_eq_id, id_eq, mul_pow]

lemma dim_kernel (L : E4 →ₗ[ℝ] (Fin 3 → ℝ)) :
    ∃ x : E4, x ≠ 0 ∧ L x = 0 := by
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp)
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨x, hne, hx⟩

lemma spectral_bound (A B D : E4 →ₗ[ℝ] E4)
    (hA : A.IsPositive) (hB : B.IsSymmetric) (c : ℝ)
    (hD : ∀ x, ‖D x‖ ^ 2 ≤ c * ‖x‖ ^ 2)
    (hform : ∀ x, ⟪x, B x⟫_ℝ ≤ ‖A (D x)‖ ^ 2) :
    hB.eigenvalues dim4 2 ≤ c * (hA.1.eigenvalues dim4 2)^2 := by
  let a := hA.1.eigenvectorBasis dim4
  let b := hB.eigenvectorBasis dim4
  let L : E4 →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi
    ![(innerSL ℝ (a 0)).toLinearMap.comp D,
      (innerSL ℝ (a 1)).toLinearMap.comp D,
      (innerSL ℝ (b 3)).toLinearMap]
  obtain ⟨x, hx, hL⟩ := dim_kernel L
  have ha0 : a.repr (D x) 0 = 0 := by
    simpa [L, OrthonormalBasis.repr_apply_apply] using congrFun hL 0
  have ha1 : a.repr (D x) 1 = 0 := by
    simpa [L, OrthonormalBasis.repr_apply_apply] using congrFun hL 1
  have hb3 : b.repr x 3 = 0 := by
    simpa [L, OrthonormalBasis.repr_apply_apply] using congrFun hL 2
  have lower : hB.eigenvalues dim4 2 * ‖x‖^2 ≤ ⟪x, B x⟫_ℝ := by
    rw [repr_norm b, sym_quad B hB, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hi2 : i ≤ 2
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues_antitone dim4 hi2) (sq_nonneg _)
    · have hi3 : i = 3 := by omega
      subst i
      change _ * (b.repr x 3)^2 ≤ _ * (b.repr x 3)^2
      rw [hb3]
      simp
  have upper : ‖A (D x)‖^2 ≤ (hA.1.eigenvalues dim4 2)^2 * ‖D x‖^2 := by
    rw [sym_norm A hA.1, repr_norm a, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hi2 : 2 ≤ i
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hA.nonneg_eigenvalues dim4 i)
          (hA.1.eigenvalues_antitone dim4 hi2) 2) (sq_nonneg _)
    · have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · change _ * (a.repr (D x) 0)^2 ≤ _ * (a.repr (D x) 0)^2
        rw [ha0]
        simp
      · change _ * (a.repr (D x) 1)^2 ≤ _ * (a.repr (D x) 1)^2
        rw [ha1]
        simp
  have h := lower.trans ((hform x).trans (upper.trans
    (mul_le_mul_of_nonneg_left (hD x) (sq_nonneg _))))
  have hxpos : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  apply (mul_le_mul_iff_left₀ hxpos).mp
  nlinarith only [h]

lemma matrix_positive (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.PosSemidef) :
    (toEuclideanLin R).IsPositive := by
  refine ⟨isSymmetric_toEuclideanLin_iff.mpr hR.1, ?_⟩
  intro x
  simpa [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm] using
    hR.dotProduct_mulVec_nonneg x.ofLp

lemma H_contract (v : Fin 4 → ℝ) : v ⬝ᵥ (H 4 *ᵥ v) ≤ v ⬝ᵥ v := by
  have heq : v ⬝ᵥ (H 4 *ᵥ v) = v ⬝ᵥ v - (∑ i, v i)^2 / 4 := by
    simp [H, onesMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [heq]
  nlinarith [sq_nonneg (∑ i, v i)]

lemma diagonal_norm_bound (d : Fin 4 → ℝ) (c : ℝ) (hd : ∀ i, (d i)^2 ≤ c) (x : E4) :
    ‖toEuclideanLin (diagonal d) x‖^2 ≤ c * ‖x‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, toLpLin_apply,
    mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

lemma pearson_form (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.IsHermitian) (x : E4) :
    ⟪x, toEuclideanLin (pearson R) x⟫_ℝ ≤
      ‖toEuclideanLin R (toEuclideanLin (diagonal (fun i => (rowLen R i)⁻¹)) x)‖^2 := by
  let d := diagonal (fun i => (rowLen R i)⁻¹)
  have hsym : Rᵀ = R := hR.isSymm
  have hd : dᵀ = d := diagonal_transpose _
  have heq : x.ofLp ⬝ᵥ ((d * (R * H 4 * R) * d) *ᵥ x.ofLp) =
      (R *ᵥ (d *ᵥ x.ofLp)) ⬝ᵥ (H 4 *ᵥ (R *ᵥ (d *ᵥ x.ofLp))) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hd, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, hsym]
  rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_trivial,
    dotProduct_comm]
  change x.ofLp ⬝ᵥ ((d * (R * H 4 * R) * d) *ᵥ x.ofLp) ≤ _
  rw [heq, EuclideanSpace.norm_sq_eq]
  simp only [toLpLin_apply, Real.norm_eq_abs]
  simp only [sq_abs]
  simpa only [dotProduct, pow_two] using H_contract (R *ᵥ (d *ᵥ x.ofLp))

lemma pointwise_bound (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (c : ℝ) (hc : ∀ i, ((rowLen R i)⁻¹)^2 ≤ c) :
    GC4.nu (pearson R) ≤ c * (GC4.nu R)^2 := by
  have hP := (FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 R hR
  have h := spectral_bound (toEuclideanLin R) (toEuclideanLin (pearson R))
    (toEuclideanLin (diagonal (fun i => (rowLen R i)⁻¹)))
    (matrix_positive R hR.1) (isSymmetric_toEuclideanLin_iff.mpr hP.1.1)
    c (diagonal_norm_bound _ c hc) (pearson_form R hR.1.1)
  simp only [GC4.nu, dite_eq_left hP.1.1, dite_eq_left hR.1.1,
    Matrix.IsHermitian.eigenvalues₀]
  convert h using 1 <;> congr 1

lemma root_exists : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
  have h := (FixedPoints.FPC.isolating_intervals_coupled_quartic
    (Polynomial.C 33 * Polynomial.X ^ 4 - Polynomial.C 28 * Polynomial.X ^ 3 +
      Polynomial.C 166 * Polynomial.X ^ 2 - Polynomial.C 28 * Polynomial.X + Polynomial.C 1)
    rfl).2
  simpa using h

lemma compact_orb (A : Matrix (Fin 4) (Fin 4) ℝ) : IsCompact (FPC.Orb A) := by
  have heq : FPC.Orb A = Set.range (fun π : Equiv.Perm (Fin 4) => A.submatrix π π) := by
    ext M
    simp only [FPC.Orb, Set.mem_ofPred_eq, Set.mem_range]
    exact exists_congr fun _ => eq_comm
  rw [heq]
  exact (Set.finite_range _).isCompact

lemma fixedsets_props (S : Set (Matrix (Fin 4) (Fin 4) ℝ)) (hS : S ∈ GC4.rankTwoFixedSets) :
    IsCompact S ∧ ∀ R ∈ S, ∀ i, 0 < rowLen R i := by
  have hclass := FixedPoints.FPC.complete_four_dimensional_fixed_point_classification
    (by norm_num) root_exists GC4.SignFixed rfl
  have hfixed : S ⊆ FixedPointSet 4 := by
    intro R hR
    rw [hclass.1]
    simp only [GC4.rankTwoFixedSets, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl
    · simp [hR]
    · simp [hR]
    · simp [hR]
  refine ⟨?_, fun R hR => FixedPoints.Goal.every_d_i_is_positive_on 4
    (by norm_num) R (hfixed hR).1⟩
  simp only [GC4.rankTwoFixedSets, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl | rfl
  · exact compact_orb _
  · exact compact_orb _
  · have heq : FPC.A = ⋃ π : Equiv.Perm (Fin 4),
        (fun u : ℝ => (CFP.R u).submatrix π π) '' Set.Icc (1 / 3 : ℝ) 1 := by
      ext M
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨u, hu, π, hπ⟩
        exact ⟨π, u, hu, hπ.symm⟩
      · rintro ⟨π, u, hu, hπ⟩
        exact ⟨u, hu, π, hπ.symm⟩
    rw [heq]
    exact isCompact_iUnion fun π => isCompact_Icc.image_of_continuousOn (hclass.2.2.1 π)

lemma rowLenSq_continuous (i : Fin 4) :
    Continuous (fun R : Matrix (Fin 4) (Fin 4) ℝ => rowLenSq R i) := by
  unfold rowLenSq
  fun_prop

theorem solution :
    ∀ (S : Set (Matrix (Fin 4) (Fin 4) ℝ)), S ∈ GC4.rankTwoFixedSets →
  ∃ (K : ℝ) (U : Set (Matrix (Fin 4) (Fin 4) ℝ)),
    0 < K ∧ IsOpen U ∧ S ⊆ U ∧
      ∀ (R : Matrix (Fin 4) (Fin 4) ℝ),
        NaturalDomain R → R ∈ U → GC4.nu (pearson R) ≤ K * (GC4.nu R) ^ 2 := by
  intro S hS
  classical
  obtain ⟨hcompact, hpos⟩ := fixedsets_props S hS
  by_cases hne : S.Nonempty
  · let T : Set ℝ := ⋃ i : Fin 4, (fun R => rowLenSq R i) '' S
    have hT : IsCompact T := isCompact_iUnion fun i =>
      hcompact.image (rowLenSq_continuous i)
    have hTne : T.Nonempty := by
      obtain ⟨R, hR⟩ := hne
      exact ⟨rowLenSq R 0, Set.mem_iUnion.mpr ⟨0, R, hR, rfl⟩⟩
    obtain ⟨m, hm, hmin⟩ := hT.exists_isMinOn hTne continuous_id.continuousOn
    have hmpos : 0 < m := by
      obtain ⟨i, R, hR, rfl⟩ := Set.mem_iUnion.mp hm
      exact Real.sqrt_pos.mp (hpos R hR i)
    let ε := m / 2
    have hε : 0 < ε := half_pos hmpos
    let U : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
      ⋂ i : Fin 4, {R | ε < rowLenSq R i}
    refine ⟨ε⁻¹, U, inv_pos.mpr hε, ?_, ?_, ?_⟩
    · exact isOpen_iInter_of_finite fun i =>
        (rowLenSq_continuous i).isOpen_preimage _ isOpen_Ioi
    · intro R hR
      apply Set.mem_iInter.mpr
      intro i
      have hlow : m ≤ rowLenSq R i := hmin (Set.mem_iUnion.mpr ⟨i, R, hR, rfl⟩)
      change m / 2 < rowLenSq R i
      linarith
    · intro R hR hRU
      apply pointwise_bound R hR
      intro i
      have hlow : ε < rowLenSq R i := Set.mem_iInter.mp hRU i
      have hsqrt : (rowLen R i)^2 = rowLenSq R i :=
        Real.sq_sqrt (le_of_lt (hε.trans hlow))
      rw [inv_pow, hsqrt]
      simpa only [one_div] using one_div_le_one_div_of_le hε hlow.le
  · have hzero : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨1, ∅, by norm_num, isOpen_empty, ?_, ?_⟩
    · simp [hzero]
    · intro R hR hRU
      exact False.elim hRU

end FixedPoints.Proofs.GC4.quadratic_transverse_estimate
