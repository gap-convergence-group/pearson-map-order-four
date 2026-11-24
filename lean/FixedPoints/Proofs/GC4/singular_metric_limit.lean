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
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.singular_metric_limit

lemma corr_residual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (hd : ∀ i, A i i = 1) (i p : Fin n) :
    0 ≤ 1 - A i p ^ 2 ∧
    (A i p ^ 2 = 1 → ∀ j, A i j = A i p * A p j) := by
  have hs (a b) : A b a = A a b := by simpa using hA.isHermitian.apply a b
  let v := Pi.single i (1 : ℝ) - A i p • Pi.single p (1 : ℝ)
  have he : star v ⬝ᵥ A *ᵥ v = 1 - A i p ^ 2 := by
    simp [v, mulVec_sub, mulVec_smul, mulVec_single, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, single_dotProduct,
      hd, hs p i, pow_two]
  constructor
  · rw [← he]; exact hA.dotProduct_mulVec_nonneg v
  · intro h j
    have hz : A *ᵥ v = 0 := hA.dotProduct_mulVec_zero_iff.mp (by rw [he, h]; ring)
    have hj := congrFun hz j
    simp [v, mulVec_sub, mulVec_smul, mulVec_single, hs i j, hs p j] at hj
    linarith

lemma span_eq_of_cross (x y : Fin 2 → ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x 0 * y 1 - x 1 * y 0 = 0) :
    Submodule.span ℝ {x} = Submodule.span ℝ {y} := by
  have mem (u v : Fin 2 → ℝ) (hu : u ≠ 0)
      (hc : u 0 * v 1 - u 1 * v 0 = 0) : v ∈ Submodule.span ℝ {u} := by
    apply Submodule.mem_span_singleton.mpr
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := by
        intro hh
        apply hu
        ext k
        fin_cases k <;> simp_all
      refine ⟨v 1 / u 1, ?_⟩
      ext k
      fin_cases k
      · simp [h0]
        simp only [h0, zero_mul, zero_sub, neg_eq_zero] at hc
        exact ((mul_eq_zero.mp hc).resolve_left h1).symm
      · simp [h1]
    · refine ⟨v 0 / u 0, ?_⟩
      ext k
      fin_cases k
      · simp [h0]
      · change v 0 / u 0 * u 1 = v 1
        field_simp
        nlinarith only [hc]
  apply le_antisymm
  · exact Submodule.span_le.mpr (by simpa using mem y x hy (by nlinarith))
  · exact Submodule.span_le.mpr (by simpa using mem x y hx h)

lemma kernel_cross (A : Matrix (Fin 2) (Fin 2) ℝ) (ht : A.trace = 1)
    (x y : Fin 2 → ℝ) (hx : A *ᵥ x = 0) (hy : A *ᵥ y = 0) :
    x 0 * y 1 - x 1 * y 0 = 0 := by
  have hx0 := congrFun hx 0
  have hx1 := congrFun hx 1
  have hy0 := congrFun hy 0
  have hy1 := congrFun hy 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at hx0 hx1 hy0 hy1
  have h0 : A 0 0 * (x 0 * y 1 - x 1 * y 0) = 0 := by
    linear_combination y 1 * hx0 - x 1 * hy0
  have h1 : A 1 1 * (x 0 * y 1 - x 1 * y 0) = 0 := by
    linear_combination x 0 * hy1 - y 0 * hx1
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht
  linear_combination h0 + h1 - (x 0 * y 1 - x 1 * y 0) * ht

lemma bilinear_sq (A : Matrix (Fin 2) (Fin 2) ℝ) (hs : A.IsHermitian)
    (hd : A.det = 0) (x y : Fin 2 → ℝ) :
    (x ⬝ᵥ A *ᵥ y) ^ 2 = (x ⬝ᵥ A *ᵥ x) * (y ⬝ᵥ A *ᵥ y) := by
  have hs' : A 1 0 = A 0 1 := by simpa using hs.apply 0 1
  simp only [Matrix.det_fin_two, hs'] at hd
  simp only [dotProduct, mulVec, Fin.sum_univ_two, hs']
  linear_combination -(x 0 * y 1 - x 1 * y 0) ^ 2 * hd

lemma two_lines_of_corr (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A.PosSemidef) (hd : ∀ i, A i i = 1) (e p : Fin 4)
    (hsq : ∀ i, i ≠ e → A i p ^ 2 = 1) :
    ∃ (Y : Matrix (Fin 4) (Fin 2) ℝ) (L₁ L₂ : Submodule ℝ (Fin 2 → ℝ)),
      FixedPoints.GC4.AreGramVectors A Y ∧
      FixedPoints.GC4.IsPlanarLine L₁ ∧ FixedPoints.GC4.IsPlanarLine L₂ ∧
      ∀ i, Y i ∈ L₁ ∨ Y i ∈ L₂ := by
  classical
  let Y : Matrix (Fin 4) (Fin 2) ℝ := fun i =>
    if i = e then ![A e p, Real.sqrt (1 - A e p ^ 2)] else ![A i p, 0]
  have hb := (corr_residual A hA hd e p).1
  have hroot := Real.sq_sqrt hb
  have hu : ∀ i, ∑ k, Y i k ^ 2 = 1 := by
    intro i
    by_cases hi : i = e
    · simp [Y, hi, Fin.sum_univ_two, hroot]
    · simp [Y, hi, Fin.sum_univ_two, hsq i hi]
  have hsym (i j) : A j i = A i j := by simpa using hA.isHermitian.apply i j
  have hr (i) (hi : i ≠ e) (j) : A i j = A i p * A p j :=
    (corr_residual A hA hd i p).2 (hsq i hi) j
  have hgram : A = Y * Yᵀ := by
    ext i j
    change A i j = ∑ k, Y i k * Y j k
    by_cases hi : i = e <;> by_cases hj : j = e
    · subst i; subst j
      simp [Y, Fin.sum_univ_two, ← pow_two, hroot, hd]
    · subst i
      simpa [Y, hj, Fin.sum_univ_two, hsym e j, hsym e p, mul_comm] using hr j hj e
    · subst j
      simpa [Y, hi, Fin.sum_univ_two, hsym e p] using hr i hi e
    · simpa [Y, hi, hj, Fin.sum_univ_two, hsym j p] using hr i hi j
  have hye : Y e ≠ 0 := by
    intro hz
    have h := hu e
    simp [hz] at h
  refine ⟨Y, Submodule.span ℝ {(![1, 0] : Fin 2 → ℝ)},
    Submodule.span ℝ {Y e}, ⟨hgram, hu⟩, ?_, ?_, ?_⟩
  · exact finrank_span_singleton (by intro h; have := congrFun h 0; norm_num at this)
  · exact finrank_span_singleton hye
  · intro i
    by_cases hi : i = e
    · subst i
      exact Or.inr (Submodule.mem_span_singleton_self _)
    · left
      apply Submodule.mem_span_singleton.mpr
      refine ⟨A i p, ?_⟩
      ext k
      fin_cases k <;> simp [Y, hi]

lemma metric_sq (X : Matrix (Fin 4) (Fin 2) ℝ)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : FixedPoints.GC4.IsPlanarMetric X A B) (i j : Fin 4) :
    A i j ^ 2 * (X i ⬝ᵥ B *ᵥ X i) * (X j ⬝ᵥ B *ᵥ X j) =
      (X i ⬝ᵥ B *ᵥ X j) ^ 2 := by
  have hn (k) : X k ≠ 0 := by
    intro hz
    have he := h.2.1 k
    simp [hz] at he
  have hp (k) : 0 < X k ⬝ᵥ B *ᵥ X k := by
    simpa using h.2.2.1.dotProduct_mulVec_pos (hn k)
  rw [h.2.2.2 i j, div_pow, mul_pow, Real.sq_sqrt (hp i).le,
    Real.sq_sqrt (hp j).le]
  rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (hp i).ne' (hp j).ne')]

lemma metric_limit_sq (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hm : ∀ n, FixedPoints.GC4.IsPlanarMetric X (R n) (M n))
    (Mlim : Matrix (Fin 2) (Fin 2) ℝ) (Rlim : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : Tendsto M atTop (𝓝 Mlim)) (hR : Tendsto R atTop (𝓝 Rlim))
    (hd : Mlim.det = 0) (hs : Mlim.IsHermitian) (i j : Fin 4)
    (hi : X i ⬝ᵥ Mlim *ᵥ X i ≠ 0) (hj : X j ⬝ᵥ Mlim *ᵥ X j ≠ 0) :
    Rlim i j ^ 2 = 1 := by
  have hc (x y : Fin 2 → ℝ) :
      Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => x ⬝ᵥ A *ᵥ y) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have hb (x y : Fin 2 → ℝ) := ((hc x y).tendsto Mlim).comp hM
  have hr : Tendsto (fun n => R n i j) atTop (𝓝 (Rlim i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR i) j
  have he : Rlim i j ^ 2 * (X i ⬝ᵥ Mlim *ᵥ X i) * (X j ⬝ᵥ Mlim *ᵥ X j) =
      (X i ⬝ᵥ Mlim *ᵥ X j) ^ 2 := by
    apply tendsto_nhds_unique ((hr.pow 2).mul (hb (X i) (X i)) |>.mul (hb (X j) (X j)))
    simpa only [Function.comp_apply, metric_sq X _ _ (hm _)] using
      (hb (X i) (X j)).pow 2
  rw [bilinear_sq Mlim hs hd] at he
  apply (mul_right_cancel₀ (mul_ne_zero hi hj))
  simpa [mul_assoc] using he

theorem solution :
    ∀ (X : Matrix (Fin 4) (Fin 2) ℝ)
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
  (∀ i j : Fin 4, i ≠ j →
    Submodule.span ℝ {X i} ≠ Submodule.span ℝ {X j}) →
  (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range X)) →
  GC4.IsLegalOrbit R →
  (∀ n : ℕ, GC4.IsPlanarMetric X (R n) (M n) ∧ (M n).trace = 1) →
  ∀ (φ : ℕ → ℕ) (Mlim : Matrix (Fin 2) (Fin 2) ℝ)
      (Rlim : Matrix (Fin 4) (Fin 4) ℝ),
    StrictMono φ →
    Tendsto (M ∘ φ) atTop (nhds Mlim) →
    Mlim.det = 0 →
    Tendsto (R ∘ φ) atTop (nhds Rlim) →
    ∃ (Y : Matrix (Fin 4) (Fin 2) ℝ)
      (L₁ L₂ : Submodule ℝ (Fin 2 → ℝ)),
      GC4.AreGramVectors Rlim Y ∧
      GC4.IsPlanarLine L₁ ∧ GC4.IsPlanarLine L₂ ∧
      ∀ i : Fin 4, Y i ∈ L₁ ∨ Y i ∈ L₂ := by
  classical
  intro X R M hdist _hinter hlegal hmetric φ Mlim Rlim _hmono hM hdet hR
  have hMp : Mlim.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hM
    (Eventually.of_forall fun n => (hmetric (φ n)).1.2.2.1.posSemidef)
  have hRp : Rlim.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hR
    (Eventually.of_forall fun n => (hlegal.1 (φ n)).1)
  have hc : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => A.trace) := by
    unfold Matrix.trace
    fun_prop
  have ht : Mlim.trace = 1 := by
    have h : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 Mlim.trace) := by
      convert (hc.tendsto Mlim).comp hM using 1
      ext n
      exact (hmetric (φ n)).2.symm
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hdiag (i : Fin 4) : Rlim i i = 1 := by
    have h : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (Rlim i i)) := by
      convert tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR i) i using 1
      ext n
      exact ((hlegal.1 (φ n)).2.1 i).symm
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hn (i : Fin 4) : X i ≠ 0 := by
    intro hz
    have h := (hmetric 0).1.2.1 i
    simp [hz] at h
  let q : Fin 4 → ℝ := fun i => X i ⬝ᵥ Mlim *ᵥ X i
  have huniq (i j : Fin 4) (hi : q i = 0) (hj : q j = 0) : i = j := by
    by_contra hij
    apply hdist i j hij
    apply span_eq_of_cross (X i) (X j) (hn i) (hn j)
    apply kernel_cross Mlim ht
    · exact hMp.dotProduct_mulVec_zero_iff.mp (by simpa [q] using hi)
    · exact hMp.dotProduct_mulVec_zero_iff.mp (by simpa [q] using hj)
  obtain ⟨e, he⟩ : ∃ e : Fin 4, ∀ i, i ≠ e → q i ≠ 0 := by
    by_cases hz : ∃ e, q e = 0
    · obtain ⟨e, he⟩ := hz
      exact ⟨e, fun i hi hzero => hi (huniq i e hzero he)⟩
    · exact ⟨0, fun i _ hzero => hz ⟨i, hzero⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin 4, q p ≠ 0 := by
    by_cases h : (0 : Fin 4) = e
    · exact ⟨1, he 1 (by subst e; decide)⟩
    · exact ⟨0, he 0 h⟩
  apply two_lines_of_corr Rlim hRp hdiag e p
  intro i hi
  exact metric_limit_sq X (R ∘ φ) (M ∘ φ) (fun n => (hmetric (φ n)).1)
    Mlim Rlim hM hR hdet hMp.isHermitian i p (he i hi) hp

end FixedPoints.Proofs.GC4.singular_metric_limit
