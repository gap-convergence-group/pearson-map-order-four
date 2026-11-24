import FixedPoints.Defs
import FixedPoints.FPCDefs
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.IsStationary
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
import FixedPoints.Cards.FPC.four_dimensional_rank_three_classification
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.CFP.natural_domain_rank_forward_invariance
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.rank_three_fixed_points_by_kernel

lemma fixed_equation (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hp : ∀ i, 0 < rowLen R i) :
    pearson R = R ↔ R * H 4 * R = D R * R * D R := by
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [pearson, diagonal_mul, mul_diagonal] at hij
    simp only [D, diagonal_mul, mul_diagonal]
    field_simp [(hp i).ne', (hp j).ne'] at hij
    nlinarith [hij]
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [D, diagonal_mul, mul_diagonal] at hij
    simp only [pearson, diagonal_mul, mul_diagonal]
    rw [hij]
    field_simp [(hp i).ne', (hp j).ne']

lemma T_perm (σ : Equiv.Perm (Fin 4)) : FPC.T.submatrix σ σ = FPC.T := by
  ext i j
  simp [FPC.T, submatrix_apply, Matrix.one_apply, onesMat, σ.injective.eq_iff]

lemma kernel_unperm (A : Matrix (Fin 4) (Fin 4) ℝ)
    (σ : Equiv.Perm (Fin 4)) (w : Fin 4 → ℝ)
    (hw : A.submatrix σ σ *ᵥ w = 0) : A *ᵥ (w ∘ σ.symm) = 0 := by
  rw [submatrix_mulVec_equiv] at hw
  ext i
  have hi := congrFun hw (σ.symm i)
  simpa using hi

lemma kernel_T (w : Fin 4 → ℝ) (hw : FPC.T *ᵥ w = 0) :
    ∀ i, w i = w 0 := by
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  have h2 := congrFun hw 2
  have h3 := congrFun hw 3
  norm_num [FPC.T, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply, onesMat] at h0 h1 h2 h3
  intro i
  fin_cases i <;> norm_num <;> linarith

lemma kernel_U (w : Fin 4 → ℝ) (hw : FPC.U *ᵥ w = 0) :
    ∀ i, w i = if i.val < 3 then w 0 else 0 := by
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  have h2 := congrFun hw 2
  have h3 := congrFun hw 3
  norm_num [FPC.U, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
  intro i
  fin_cases i <;> norm_num <;> linarith

lemma kernel_V (w : Fin 4 → ℝ) (hw : FPC.V *ᵥ w = 0) :
    ∀ i, w i = if i.val < 2 then w 0 else 0 := by
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  have h2 := congrFun hw 2
  have h3 := congrFun hw 3
  norm_num [FPC.V, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
  intro i
  fin_cases i <;> norm_num <;> linarith

lemma initial_card (k : ℕ) (hk : k ≤ 4) :
    {i : Fin 4 | i.val < k}.ncard = k := by
  calc
    {i : Fin 4 | i.val < k}.ncard = (Set.univ : Set (Fin k)).ncard := by
      apply Set.ncard_congr (fun i hi => (⟨i.val, hi⟩ : Fin k))
      · intros
        trivial
      · intro i j hi hj h
        exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
      · intro b hb
        exact ⟨⟨b.val, lt_of_lt_of_le b.isLt hk⟩, b.isLt, rfl⟩
    _ = k := by simp

lemma pattern_card (w : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
    (k : ℕ) (hk : k ≤ 4) (c : ℝ)
    (hpat : ∀ i, w (σ i) = if i.val < k then c else 0) :
    {i | 0 < w i}.ncard = if 0 < c then k else 0 := by
  classical
  have he : σ ⁻¹' {i | 0 < w i} =
      if 0 < c then {i : Fin 4 | i.val < k} else ∅ := by
    ext i
    by_cases hc : 0 < c <;> by_cases hi : i.val < k <;> simp [hpat, hc, hi]
  rw [← Set.ncard_preimage_of_injective_subset_range σ.injective
    (by simp : {i | 0 < w i} ⊆ Set.range σ), he]
  split_ifs <;> simp [initial_card k hk]

lemma pattern_not_mixed (w : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
    (k : ℕ) (c : ℝ)
    (hpat : ∀ i, w (σ i) = if i.val < k then c else 0) :
    ¬ GC4.IsMixedSign w := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have pi := hpat (σ.symm i)
  have pj := hpat (σ.symm j)
  simp only [Equiv.apply_symm_apply] at pi pj
  rw [pi] at hi
  rw [pj] at hj
  split_ifs at hi hj <;> linarith

lemma pattern_support (w : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
    (k : ℕ) (hk : k ≤ 4) (c : ℝ)
    (hpat : ∀ i, w (σ i) = if i.val < k then c else 0)
    (s : ℕ) (hs : 0 < s) (hw : GC4.HasPositiveSupport w s) : s = k := by
  have hc := pattern_card w σ k hk c hpat
  rw [hw.2] at hc
  split_ifs at hc <;> omega

lemma positive_support_four (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
    GC4.HasPositiveSupport w 4 := by
  refine ⟨fun i => (hw i).le, ?_⟩
  have hs : {i | 0 < w i} = Set.univ := by ext i; simp [hw]
  rw [hs]
  simp

lemma legal_classification (R : Matrix (Fin 4) (Fin 4) ℝ) :
    (NaturalDomain R ∧ pearson R = R ∧ R.rank = 3) ↔
      R ∈ ({FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V) := by
  constructor
  · rintro ⟨hN, hf, hr⟩
    have hp := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hN
    exact (FixedPoints.FPC.four_dimensional_rank_three_classification R).mp
      ⟨hN.1, hN.2.1, hr, hp, (fixed_equation R hp).mp hf⟩
  · intro h
    obtain ⟨hpsd, hdiag, hr, hp, he⟩ :=
      (FixedPoints.FPC.four_dimensional_rank_three_classification R).mpr h
    have hsets :=
      (FixedPoints.CFP.natural_domain_rank_forward_invariance 4 (by norm_num)).2.1
    have hN : NaturalDomain R :=
      (Set.ext_iff.mp hsets R).mp ⟨hpsd, hdiag, hp⟩
    exact ⟨hN, (fixed_equation R hp).mpr he, hr⟩

theorem solution :
    ∀ R : Matrix (Fin 4) (Fin 4) ℝ,
  (NaturalDomain R → pearson R = R → R.rank = 3 →
    ∀ w : Fin 4 → ℝ,
      LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} →
        (GC4.HasPositiveSupport w 2 → R ∈ FPC.Orb FPC.V) ∧
        (GC4.HasPositiveSupport w 3 → R ∈ FPC.Orb FPC.U) ∧
        ((∀ i, 0 < w i) → R = FPC.T) ∧
        ¬ GC4.IsMixedSign w) ∧
  ((NaturalDomain R ∧ pearson R = R ∧ R.rank = 3) ↔
    R ∈ FPC.Orb FPC.V ∨ R ∈ FPC.Orb FPC.U ∨ R ∈ FPC.Orb FPC.T) := by
  intro R
  constructor
  · intro hN hf hr w hker
    have hw : R *ᵥ w = 0 := by
      change w ∈ LinearMap.ker R.mulVecLin
      rw [hker]
      exact Submodule.subset_span (by simp)
    rcases (legal_classification R).mp ⟨hN, hf, hr⟩ with (hT | hU) | hV
    · have hRT : R = FPC.T := hT
      have hpat : ∀ i : Fin 4, w i = if i.val < 4 then w 0 else 0 := by
        intro i
        simpa [i.isLt] using kernel_T w (hRT ▸ hw) i
      refine ⟨?_, ?_, fun _ => hRT,
        pattern_not_mixed w (Equiv.refl _) 4 (w 0) hpat⟩
      · intro hs
        have hc := pattern_support w (Equiv.refl _) 4 (by norm_num) (w 0)
          hpat 2 (by norm_num) hs
        norm_num at hc
      · intro hs
        have hc := pattern_support w (Equiv.refl _) 4 (by norm_num) (w 0)
          hpat 3 (by norm_num) hs
        norm_num at hc
    · obtain ⟨π, hR⟩ := hU
      have hb := kernel_unperm FPC.U π w (hR ▸ hw)
      have hpat : ∀ i : Fin 4,
          w (π.symm i) = if i.val < 3 then w (π.symm 0) else 0 :=
        kernel_U (w ∘ π.symm) hb
      refine ⟨?_, fun _ => ⟨π, hR⟩, ?_,
        pattern_not_mixed w π.symm 3 (w (π.symm 0)) hpat⟩
      · intro hs
        have hc := pattern_support w π.symm 3 (by norm_num) (w (π.symm 0))
          hpat 2 (by norm_num) hs
        norm_num at hc
      · intro hs
        have hc := pattern_support w π.symm 3 (by norm_num) (w (π.symm 0))
          hpat 4 (by norm_num) (positive_support_four w hs)
        norm_num at hc
    · obtain ⟨π, hR⟩ := hV
      have hb := kernel_unperm FPC.V π w (hR ▸ hw)
      have hpat : ∀ i : Fin 4,
          w (π.symm i) = if i.val < 2 then w (π.symm 0) else 0 :=
        kernel_V (w ∘ π.symm) hb
      refine ⟨fun _ => ⟨π, hR⟩, ?_, ?_,
        pattern_not_mixed w π.symm 2 (w (π.symm 0)) hpat⟩
      · intro hs
        have hc := pattern_support w π.symm 2 (by norm_num) (w (π.symm 0))
          hpat 3 (by norm_num) hs
        norm_num at hc
      · intro hs
        have hc := pattern_support w π.symm 2 (by norm_num) (w (π.symm 0))
          hpat 4 (by norm_num) (positive_support_four w hs)
        norm_num at hc
  · rw [legal_classification]
    constructor
    · rintro ((hT | hU) | hV)
      · exact Or.inr (Or.inr ⟨Equiv.refl _, hT⟩)
      · exact Or.inr (Or.inl hU)
      · exact Or.inl hV
    · rintro (hV | hU | ⟨π, hT⟩)
      · exact Or.inr hV
      · exact Or.inl (Or.inr hU)
      · exact Or.inl (Or.inl (hT.trans (T_perm π)))

end FixedPoints.Proofs.GC4.rank_three_fixed_points_by_kernel
