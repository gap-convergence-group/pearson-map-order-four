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
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.convex_hull_contraction

open Matrix Finset

abbrev quad (R : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → ℝ) := a ⬝ᵥ R *ᵥ a
lemma symm_dot {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R.PosSemidef) (a b : Fin 4 → ℝ) :
    a ⬝ᵥ R *ᵥ b = b ⬝ᵥ R *ᵥ a := by
  simpa using hR.isHermitian.star_dotProduct_mulVec_comm a b
lemma symm_entry {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R.PosSemidef) (i j : Fin 4) : R j i = R i j := by
  have h := congrFun (congrFun hR.isHermitian.eq i) j
  simpa using h
lemma quad_nonneg {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R.PosSemidef) (a : Fin 4 → ℝ) : 0 ≤ quad R a := by
  simpa using hR.dotProduct_mulVec_nonneg a
lemma quad_mix {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R.PosSemidef)
    (a b : Fin 4 → ℝ) (t : ℝ) :
    quad R ((1-t) • a + t • b) =
      (1-t)^2 * quad R a + 2*t*(1-t)*(b ⬝ᵥ R *ᵥ a) + t^2 * quad R b := by
  simp only [quad, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [symm_dot hR a b]
  ring
lemma quad_single (R : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    quad R (Pi.single i 1) = R i i := by
  simp [quad, mulVec_single]
lemma minimum_exists (R : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ a ∈ stdSimplex ℝ (Fin 4), IsMinOn (quad R) (stdSimplex ℝ (Fin 4)) a := by
  apply (isCompact_stdSimplex ℝ (Fin 4)).exists_isMinOn
    ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  exact (by unfold quad dotProduct mulVec; fun_prop : Continuous (quad R)).continuousOn
lemma mu_eq {R : Matrix (Fin 4) (Fin 4) ℝ} {a : Fin 4 → ℝ}
    (ha : a ∈ stdSimplex ℝ (Fin 4)) (hm : IsMinOn (quad R) (stdSimplex ℝ (Fin 4)) a) :
    GC4.mu R = Real.sqrt (quad R a) := by
  unfold GC4.mu
  congr 1
  apply le_antisymm
  · apply csInf_le
    · exact ⟨quad R a, by rintro _ ⟨b,hb,hs,rfl⟩; exact hm ⟨hb,hs⟩⟩
    · exact ⟨a, ha.1, ha.2, rfl⟩
  · refine le_csInf ?_ ?_
    · exact ⟨quad R a, a, ha.1, ha.2, rfl⟩
    · rintro _ ⟨b,hb,hs,rfl⟩
      exact hm ⟨hb,hs⟩
lemma min_poly (q v b : ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, q ≤ q + 2*t*(v-q) + t^2*b) : q ≤ v := by
  have hm : IsMinOn (fun t : ℝ => q + 2*t*(v-q) + t^2*b) (Set.Icc 0 1) 0 := by
    intro t ht
    simpa using h t ht
  have hd : HasDerivAt (fun t : ℝ => q + 2*t*(v-q) + t^2*b) (2*(v-q)) 0 := by
    convert (((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (v-q)).const_add q).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const b)) using 1 <;> simp [Pi.add_def]
  have hc : (1:ℝ) ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 0 := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset
      (s := Set.Icc (0:ℝ) 1) (x := (0:ℝ)) (y := 1)
      (by rw [segment_eq_Icc (by norm_num : (0:ℝ) ≤ 1)])
  have hh := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt hc
  change 0 ≤ 1 * (2*(v-q)) at hh
  linarith
lemma min_coordinate {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R.PosSemidef)
    (hdiag : ∀ i, R i i = 1) {a : Fin 4 → ℝ} (ha : a ∈ stdSimplex ℝ (Fin 4))
    (hm : IsMinOn (quad R) (stdSimplex ℝ (Fin 4)) a) (i : Fin 4) :
    quad R a ≤ (R *ᵥ a) i := by
  apply min_poly (quad R a) ((R *ᵥ a) i) (1 - 2*(R *ᵥ a) i + quad R a)
  intro t ht
  have hh := hm ((convex_stdSimplex ℝ (Fin 4)) ha (single_mem_stdSimplex ℝ i)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1))
  change quad R a ≤ quad R ((1-t) • a + t • Pi.single i 1) at hh
  rw [quad_mix hR, quad_single, hdiag i] at hh
  simp only [single_dotProduct, one_mul] at hh
  nlinarith [hh]
lemma min_active {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R.PosSemidef)
    (hdiag : ∀ i, R i i = 1) {a : Fin 4 → ℝ} (ha : a ∈ stdSimplex ℝ (Fin 4))
    (hm : IsMinOn (quad R) (stdSimplex ℝ (Fin 4)) a) (i : Fin 4) (hi : 0 < a i) :
    (R *ᵥ a) i = quad R a := by
  have hnn : ∀ j ∈ (univ : Finset (Fin 4)), 0 ≤ a j * ((R *ᵥ a) j - quad R a) := by
    intro j _
    exact mul_nonneg (ha.1 j) (sub_nonneg.mpr (min_coordinate hR hdiag ha hm j))
  have hz : ∑ j, a j * ((R *ᵥ a) j - quad R a) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ha.2, one_mul]
    exact sub_self _
  have hzi := (sum_eq_zero_iff_of_nonneg hnn).mp hz i (mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzi).resolve_left hi.ne')
lemma coordinate_sq_le {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R.PosSemidef)
    (hdiag : ∀ i, R i i = 1) (a : Fin 4 → ℝ) (i : Fin 4) :
    ((R *ᵥ a) i)^2 ≤ quad R a := by
  have hn := quad_nonneg hR (a - (R *ᵥ a) i • Pi.single i 1)
  have he : a ⬝ᵥ R *ᵥ Pi.single i 1 = (R *ᵥ a) i := by
    rw [symm_dot hR]
    simp
  simp only [quad, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul] at hn
  rw [he] at hn
  simp [mulVec_single, hdiag] at hn
  nlinarith
lemma min_lt_one {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : NaturalDomain R)
    {a : Fin 4 → ℝ} (ha : a ∈ stdSimplex ℝ (Fin 4))
    (hm : IsMinOn (quad R) (stdSimplex ℝ (Fin 4)) a) : quad R a < 1 := by
  have hle : quad R a ≤ 1 := by
    have h := hm (single_mem_stdSimplex ℝ (0 : Fin 4))
    change quad R a ≤ quad R (Pi.single 0 1) at h
    simpa only [quad_single, hR.2.1] using h
  apply lt_of_le_of_ne hle
  intro heq
  apply hR.2.2
  ext i j
  change R i j = 1
  have he : (Pi.single j (1:ℝ)) ⬝ᵥ R *ᵥ Pi.single i 1 = R i j := by
    simp [mulVec_single, symm_entry hR.1 i j]
  have h := hm ((convex_stdSimplex ℝ (Fin 4))
    (single_mem_stdSimplex ℝ i) (single_mem_stdSimplex ℝ j)
    (by norm_num : (0:ℝ) ≤ 1-(1/2)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)-1/2+1/2=1))
  change quad R a ≤ quad R ((1-(1/2:ℝ)) • Pi.single i 1 + (1/2:ℝ) • Pi.single j 1) at h
  rw [heq, quad_mix hR.1, quad_single, quad_single, hR.2.1 i, hR.2.1 j, he] at h
  have hb := coordinate_sq_le hR.1 hR.2.1 (Pi.single j 1) i
  simp [mulVec_single, quad_single, hR.2.1] at hb
  nlinarith [(le_abs_self (R i j)).trans hb]
lemma mu_sq_le {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R.PosSemidef)
    {a : Fin 4 → ℝ} (ha : a ∈ stdSimplex ℝ (Fin 4)) : (GC4.mu R)^2 ≤ quad R a := by
  have hn : 0 ≤ sInf {t | ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1 ∧ t = quad R b} := by
    apply le_csInf
    · exact ⟨quad R a, a, ha.1, ha.2, rfl⟩
    · rintro _ ⟨b, _, _, rfl⟩
      exact quad_nonneg hR b
  unfold GC4.mu
  rw [Real.sq_sqrt hn]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨b, _, _, rfl⟩
    exact quad_nonneg hR b
  · exact ⟨a, ha.1, ha.2, rfl⟩
noncomputable def center (v : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => v i - (∑ j, v j)/4
lemma center_norm (v : Fin 4 → ℝ) :
    ∑ i, (center v i)^2 = v ⬝ᵥ H 4 *ᵥ v := by
  norm_num [center, H, onesMat, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]
  ring
lemma center_norm_eq (v : Fin 4 → ℝ) :
    ∑ i, (center v i)^2 = (∑ i, v i^2) - (∑ i, v i)^2/4 := by
  simp only [center, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  ring
lemma row_sq (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.PosSemidef) (i : Fin 4) :
    rowLenSq R i = ∑ j, (center (R i) j)^2 := by
  rw [center_norm, dotProduct_mulVec]
  have hc : R.col i = R i := funext (symm_entry hR i)
  change (R i ᵥ* H 4) ⬝ᵥ R.col i = (R i ᵥ* H 4) ⬝ᵥ R i
  rw [hc]
lemma center_dot (v w : Fin 4 → ℝ) :
    center v ⬝ᵥ w = v ⬝ᵥ w - (∑ i, v i)/4 * (∑ i, w i) := by
  simp only [center, dotProduct, sub_mul, sum_sub_distrib, ← mul_sum]
lemma contrast_sq (a : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j, ((Pi.single i 1 : Fin 4 → ℝ) j - a j)^2 = 1 - 2*a i + ∑ j, a j^2 := by
  simp only [sq]
  change (Pi.single i 1 - a) ⬝ᵥ (Pi.single i 1 - a) = _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  simp only [single_dotProduct, dotProduct_single, Pi.single_eq_same, mul_one, one_mul]
  change 1 - a i - (a i - ∑ j, a j*a j) = _
  ring
lemma contrast_dot (R : Matrix (Fin 4) (Fin 4) ℝ) (hdiag : ∀ i, R i i = 1)
    (a : Fin 4 → ℝ) (hs : ∑ i, a i = 1) (i : Fin 4) :
    center (R i) ⬝ᵥ (Pi.single i 1 - a) = 1 - (R *ᵥ a) i := by
  rw [center_dot]
  simp [sum_sub_distrib, hs, dotProduct_sub, hdiag, mulVec]
lemma contrast_bound (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.PosSemidef)
    (hdiag : ∀ i, R i i = 1) (a : Fin 4 → ℝ) (hs : ∑ i, a i = 1) (i : Fin 4) :
    (1 - (R *ᵥ a) i)^2 ≤ (rowLen R i)^2 * (1 - 2*a i + ∑ j, a j^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 4))
    (center (R i)) (fun j => (Pi.single i 1 : Fin 4 → ℝ) j - a j)
  change (center (R i) ⬝ᵥ (Pi.single i 1 - a))^2 ≤ _ at h
  rw [contrast_dot R hdiag a hs i, contrast_sq, ← row_sq R hR] at h
  have hn : 0 ≤ rowLenSq R i := by
    rw [row_sq R hR]
    positivity
  simpa only [rowLen, Real.sq_sqrt hn] using h
lemma tangent_bound (a d c : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (h : a^2 ≤ d^2*c) : a*(9-4*c) ≤ 3*Real.sqrt 3*d := by
  let s := Real.sqrt c
  let k := Real.sqrt 3
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hs2 : s^2 = c := Real.sq_sqrt hc
  have hk2 : k^2 = 3 := Real.sq_sqrt (by norm_num)
  have had : a ≤ d*s := by nlinarith [mul_nonneg hd hs]
  have hp := mul_nonneg (sq_nonneg (2*s-k)) (show 0 ≤ s+k by positivity)
  have hsk : s*(9-4*c) ≤ 3*k := by nlinarith [hp]
  by_cases hb : 0 ≤ 9-4*c
  · have h1 := mul_le_mul_of_nonneg_right had hb
    have h2 := mul_le_mul_of_nonneg_left hsk hd
    nlinarith [h1,h2]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hb)) (by positivity)
lemma weighted_contrast (a : Fin 4 → ℝ) (ha : a ∈ stdSimplex ℝ (Fin 4)) :
    ∑ i, a i*(1-2*a i+∑ j, a j^2) = 1-∑ i, a i^2 := by
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul, ha.2, one_mul]
  have h : (∑ i, a i * (2*a i)) = 2*∑ i, a i^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [h]
  ring
lemma simplex_sq (a : Fin 4 → ℝ) (hs : ∑ i, a i = 1) : 1/4 ≤ ∑ i, a i^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 4)) a (fun _ => (1:ℝ))
  norm_num [hs] at h
  linarith
lemma length_lower (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (a : Fin 4 → ℝ) (ha : a ∈ stdSimplex ℝ (Fin 4))
    (hm : IsMinOn (quad R) (stdSimplex ℝ (Fin 4)) a) :
    2*(1-quad R a) ≤ Real.sqrt 3 * ∑ i, a i*rowLen R i := by
  let A := 1-quad R a
  let c := fun i => 1-2*a i+∑ j, a j^2
  have hA : 0 ≤ A := sub_nonneg.mpr (min_lt_one hR ha hm).le
  have hd : ∀ i, 0 ≤ rowLen R i := fun i => Real.sqrt_nonneg _
  have hpoint : ∀ i, a i*(A*(9-4*c i)) ≤ a i*(3*Real.sqrt 3*rowLen R i) := by
    intro i
    rcases (ha.1 i).eq_or_lt with hz | hp
    · rw [← hz]
      simp
    · apply mul_le_mul_of_nonneg_left _ (ha.1 i)
      apply tangent_bound A (rowLen R i) (c i) hA (hd i)
      · dsimp [c]
        rw [← contrast_sq]
        positivity
      · have h := contrast_bound R hR.1 hR.2.1 a ha.2 i
        rw [min_active hR.1 hR.2.1 ha hm i hp] at h
        exact h
  have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 4))) => hpoint i)
  have he1 : (∑ i, a i*(A*(9-4*c i))) = A*(9-4*(1-∑ i, a i^2)) := by
    calc
      _ = A*(9*(∑ i, a i)-4*∑ i, a i*c i) := by
        simp only [mul_sub, mul_sum, sum_sub_distrib]
        congr 1 <;> apply sum_congr rfl <;> intros <;> ring
      _ = _ := by rw [ha.2, weighted_contrast a ha]; ring
  have he2 : (∑ i, a i*(3*Real.sqrt 3*rowLen R i)) =
      3*Real.sqrt 3*∑ i, a i*rowLen R i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he1,he2] at hsum
  have hQ := simplex_sq a ha.2
  have hprod := mul_nonneg hA (sub_nonneg.mpr hQ)
  change 2*A ≤ _
  nlinarith
lemma variance_bound (v : Fin 4 → ℝ) (l u : ℝ) (hl : ∀ i, l ≤ v i)
    (hu : ∀ i, v i ≤ u) : v ⬝ᵥ H 4 *ᵥ v ≤ (u-l)^2 := by
  rw [← center_norm, center_norm_eq]
  have h : 0 ≤ ∑ i, (v i-l)*(u-v i) :=
    sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hl i)) (sub_nonneg.mpr (hu i)))
  have hs := sq_nonneg ((∑ i, v i)-2*(l+u))
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h hs ⊢
  nlinarith
lemma length_sum_pos (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (a : Fin 4 → ℝ) (ha : a ∈ stdSimplex ℝ (Fin 4)) :
    0 < ∑ i, a i*rowLen R i := by
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR
  have hex : ∃ i, 0 < a i := by
    by_contra hh
    push_neg at hh
    have hz : ∑ i, a i = 0 := sum_eq_zero (fun i _ => le_antisymm (hh i) (ha.1 i))
    linarith [ha.2]
  obtain ⟨i, hi⟩ := hex
  exact (sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (ha.1 j) (hd j).le)).mpr
    ⟨i, mem_univ i, mul_pos hi (hd i)⟩
lemma normalized_quad (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (a : Fin 4 → ℝ) (L : ℝ) (hL : 0 < L) :
    quad (pearson R) (fun i => a i*rowLen R i/L) =
      ((R *ᵥ a) ⬝ᵥ H 4 *ᵥ (R *ᵥ a)) / L^2 := by
  let b : Fin 4 → ℝ := fun i => a i*rowLen R i/L
  let E := diagonal (fun i => (rowLen R i)⁻¹)
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR
  have heb : E *ᵥ b = L⁻¹ • a := by
    ext i
    simp only [E, mulVec_diagonal, b, Pi.smul_apply, smul_eq_mul]
    field_simp [(hd i).ne']
  have hbe : b ᵥ* E = L⁻¹ • a := by
    ext i
    simp only [E, vecMul_diagonal, b, Pi.smul_apply, smul_eq_mul]
    field_simp [(hd i).ne']
  have har : a ᵥ* R = R *ᵥ a := by
    ext i
    simp only [vecMul, mulVec, dotProduct]
    apply sum_congr rfl
    intro j _
    rw [symm_entry hR.1 i j]
    ring
  change b ⬝ᵥ (E * (R * H 4 * R) * E) *ᵥ b = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, heb, dotProduct_mulVec, hbe]
  simp only [← mulVec_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec a R, har]
  field_simp

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ),
  NaturalDomain R →
    GC4.mu (pearson R) ≤ (Real.sqrt 3 / 2) * (GC4.mu R / (1 + GC4.mu R)) := by
  intro R hR
  obtain ⟨a,ha,hm⟩ := minimum_exists R
  let m := GC4.mu R
  let L := ∑ i, a i*rowLen R i
  let b : Fin 4 → ℝ := fun i => a i*rowLen R i/L
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmsq : m^2 = quad R a := by
    dsimp [m]
    rw [mu_eq ha hm, Real.sq_sqrt (quad_nonneg hR.1 a)]
  have hm1 : m < 1 := by
    have h := min_lt_one hR ha hm
    nlinarith
  have hL : 0 < L := length_sum_pos R hR a ha
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR
  have hb : b ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => div_nonneg (mul_nonneg (ha.1 i) (hd i).le) hL.le, ?_⟩
    change ∑ i, a i*rowLen R i/L = 1
    rw [← sum_div]
    exact div_self hL.ne'
  have hF := (FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 R hR
  have hf0 : 0 ≤ GC4.mu (pearson R) := Real.sqrt_nonneg _
  have hq := mu_sq_le hF.1 hb
  change (GC4.mu (pearson R))^2 ≤ quad (pearson R) (fun i => a i*rowLen R i/L) at hq
  rw [normalized_quad R hR a L hL] at hq
  have hq' := (le_div_iff₀ (sq_pos_of_pos hL)).mp hq
  have hlo : ∀ i, m^2 ≤ (R *ᵥ a) i := by
    intro i
    rw [hmsq]
    exact min_coordinate hR.1 hR.2.1 ha hm i
  have hhi : ∀ i, (R *ᵥ a) i ≤ m := by
    intro i
    have h := coordinate_sq_le hR.1 hR.2.1 a i
    nlinarith
  have hv := variance_bound (R *ᵥ a) (m^2) m hlo hhi
  have hlinear : GC4.mu (pearson R)*L ≤ m-m^2 := by
    apply (sq_le_sq₀ (mul_nonneg hf0 hL.le) (by nlinarith : 0 ≤ m-m^2)).mp
    nlinarith [hq',hv]
  have hlower := length_lower R hR a ha hm
  rw [← hmsq] at hlower
  change 2*(1-m^2) ≤ Real.sqrt 3*L at hlower
  have h1 := mul_le_mul_of_nonneg_left hlower hf0
  have h2 := mul_le_mul_of_nonneg_left hlinear (Real.sqrt_nonneg 3)
  have hprod : (1-m)*(2*(1+m)*GC4.mu (pearson R)-Real.sqrt 3*m) ≤ 0 := by
    nlinarith [h1,h2]
  have hfinal : 2*(1+m)*GC4.mu (pearson R) ≤ Real.sqrt 3*m := by
    by_contra hh
    have hpos := mul_pos (sub_pos.mpr hm1) (sub_pos.mpr (lt_of_not_ge hh))
    linarith
  change GC4.mu (pearson R) ≤ (Real.sqrt 3/2)*(m/(1+m))
  have he : (Real.sqrt 3/2)*(m/(1+m)) = (Real.sqrt 3*m)/(2*(1+m)) := by
    rw [div_mul_eq_div_div]
    ring
  rw [he]
  exact (le_div_iff₀ (by positivity : 0 < 2*(1+m))).mpr (by nlinarith [hfinal])

end FixedPoints.Proofs.GC4.convex_hull_contraction
