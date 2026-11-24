import FixedPoints.Defs
import FixedPoints.Cards.PartialCoreFinite.linear_convergence_rate_of_the_outer
open scoped BigOperators
open FixedPoints.PartialCoreFinite
namespace FixedPoints.Proofs.PartialCoreFinite.finiteness_of_core_roots_under_partial

set_option maxHeartbeats 2000000

open Filter Topology Matrix
open scoped MatrixOrder Matrix.Norms.Elementwise
open FixedPoints.Proofs.PartialCoreFinite.linear_convergence_rate_of_the_outer

lemma inverse_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    (F : E → E) (q : NNReal) (hq : q < 1) (hl : LipschitzWith q F)
    (ha : ∀ a, AnalyticAt ℝ F a) :
    ∃ g : E → E, (∀ b, g b - F (g b) = b) ∧
      (∀ a, g (a - F a) = a) ∧ ∀ b, AnalyticAt ℝ g b := by
  have hc (b : E) : ContractingWith q (fun a => F a + b) := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun a c => ?_⟩
    simpa only [dist_add_right] using hl.dist_le_mul a c
  let g : E → E := fun b => (hc b).fixedPoint (fun a => F a + b)
  have hg (b) : g b - F (g b) = b := by
    have h := (hc b).fixedPoint_isFixedPt
    change F (g b) + b = g b at h
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using h.symm)
  have hinj : Function.Injective (fun a => a - F a) := by
    intro a b hab
    dsimp only at hab
    apply (hc (a - F a)).fixedPoint_unique'
    · change F a + (a - F a) = a
      abel
    · change F b + (a - F a) = b
      rw [hab]
      abel
  refine ⟨g, hg, (fun a => hinj (hg (a - F a))), ?_⟩
  intro b
  let a := g b
  let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - fderiv ℝ F a
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hv' : v = (fderiv ℝ F a) v := sub_eq_zero.mp hv
    have hle : ‖v‖ ≤ (q : ℝ) * ‖v‖ := by
      calc
        _ = ‖(fderiv ℝ F a) v‖ := congrArg norm hv'
        _ ≤ ‖fderiv ℝ F a‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg _)
    have hq' : (q : ℝ) < 1 := hq
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hL)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hL))
  have he : (e : E →L[ℝ] E) = L := ContinuousLinearEquiv.coe_ofBijective _ _ _
  let H : E → E := fun x => x - F x
  have hHa : AnalyticAt ℝ H a := analyticAt_id.sub (ha a)
  have hd : HasFDerivAt H (e : E →L[ℝ] E) a := by
    rw [he]
    exact (hasFDerivAt_id a).sub (ha a).differentiableAt.hasFDerivAt
  have hs : HasStrictFDerivAt H (e : E →L[ℝ] E) a := by
    rw [← hd.fderiv]
    exact hHa.hasStrictFDerivAt
  let J := hs.toOpenPartialHomeomorph H
  have hmem : a ∈ J.source := hs.mem_toOpenPartialHomeomorph_source
  have hJ : (J : E → E) = H := rfl
  have hHb : H a = b := hg b
  have hJa := J.analyticAt_symm' hmem hHa hd.fderiv
  change AnalyticAt ℝ J.symm (H a) at hJa
  rw [hHb] at hJa
  apply hJa.congr
  have hright := J.eventually_right_inverse' hmem
  rw [hJ, hHb] at hright
  filter_upwards [hright] with z hz
  exact hinj (hz.trans (hg z).symm)

lemma finite_analytic_zeros (f : ℝ → ℝ) (ha : ∀ y, AnalyticAt ℝ f y)
    (hne : ∃ y, f y ≠ 0) (a b : ℝ) :
    ({y | f y = 0} ∩ Set.Icc a b).Finite := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (ha y).continuousAt
  have hk : IsCompact ({y | f y = 0} ∩ Set.Icc a b) :=
    isCompact_Icc.inter_left (isClosed_eq hc continuous_const)
  by_contra hi
  obtain ⟨z, hz, hacc⟩ := exists_nhds_ne_inf_principal_neBot hk hi
  have hf : ∃ᶠ y in 𝓝[≠] z, f y = 0 :=
    (frequently_mem_iff_neBot.mpr hacc).mono fun _ h => h.1
  have he := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun y (_ : y ∈ (Set.univ : Set ℝ)) => ha y) isPreconnected_univ (Set.mem_univ z) hf
  obtain ⟨y, hy⟩ := hne
  exact hy (he (Set.mem_univ y))

lemma psd_entry_bound {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ)
    (hD : D.PosSemidef) (B : ℝ) (hd : ∀ i, D i i ≤ B) (i j : Fin m) :
    |D i j| ≤ B := by
  have hp := hD.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hm := hD.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have hs : D j i = D i j := by simpa only [star_trivial] using hD.isHermitian.apply i j
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, single_dotProduct, one_mul, mulVec_single_one,
    col_apply, hs] at hp hm
  exact abs_le.mpr ⟨by linarith [hd i, hd j], by linarith [hd i, hd j]⟩

lemma roots_bounded {p m : ℕ} (t n : Fin m → ℝ) (r : Fin m → ℕ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ)) (hn : ∀ i, 0 < n i) :
    ∃ U : Fin m → ℝ, ∀ α, Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) α →
      ∀ i, α i ≤ U i := by
  let B : ℝ := ∑ i, n i
  let Q : ℝ := ∑ i, Real.sqrt (t i)
  let C : ℝ := 2 * p * B + 2 * p * m * B ^ 2 + 2 * (B * Q) ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => (hn i).le
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hp : (0 : ℝ) < p := (Finset.sum_nonneg fun i _ => (ht i).le).trans_lt hs
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨fun i => 1 + C / t i, ?_⟩
  intro α hα i
  let G := Core.G (Core.K0 p t) α
  let D := G - diagonal α
  have hK := (FixedPoints.Proofs.Core.G_loewner_bounds.kernel_bounds p t ht hs).2.1
  obtain ⟨hG, hEq⟩ := FixedPoints.Proofs.Core.deficit_formula.core_spec _ α hK hα.1
  have hD : D.PosSemidef := (FixedPoints.Core.G_loewner_bounds p t α ht hs hα.1).1
  have hdi (j) : D j j ≤ B := by
    have hj := hα.2 j
    have hnB : n j ≤ B := Finset.single_le_sum (fun l _ => (hn l).le) (Finset.mem_univ j)
    have hr := mul_nonneg (Nat.cast_nonneg (r j) : (0 : ℝ) ≤ r j) (hα.1 j).le
    dsimp [D, G] at *
    simp only [diagonal_apply_eq]
    linarith
  have hentry (j l) : |D j l| ≤ B := psd_entry_bound D hD B hdi j l
  have hDsq : (∑ j, D i j ^ 2) ≤ (m : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin m, B ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        nlinarith [hentry i j, sq_abs (D i j), abs_nonneg (D i j)]
      _ = _ := by simp
  have hDq : |(D *ᵥ Core.q t) i| ≤ B * Q := by
    calc
      _ ≤ ∑ j, |D i j * Core.q t j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, B * Real.sqrt (t j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, Core.q, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hentry i j) (Real.sqrt_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]
  have hGq : (G *ᵥ Core.q t) i = α i * Real.sqrt (t i) + (D *ᵥ Core.q t) i := by
    dsimp [D]
    rw [sub_mulVec]
    simp [Core.q, mulVec_diagonal]
  have hgg : (G * G) i i - α i * G i i =
      α i * D i i + (∑ j, D i j ^ 2) := by
    have hsym (j) : D j i = D i j := by
      simpa only [star_trivial] using hD.isHermitian.apply i j
    have hGD : G = diagonal α + D := by dsimp [D]; abel
    rw [hGD]
    simp only [add_mul, mul_add]
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, diagonal_apply_eq]
    simp only [mul_apply, hsym, ← pow_two]
    ring
  have hquad : (G *ᵥ Core.q t) i ^ 2 =
      (p : ℝ) * (α i * D i i + (∑ j, D i j ^ 2)) := by
    change G * Core.K0 p t * G = Core.E α * G * Core.E α at hEq
    have hh := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hEq
    have hgq : (G * vecMulVec (Core.q t) (Core.q t) * G) i i =
        (G *ᵥ Core.q t) i ^ 2 := by
      rw [mul_vecMulVec, vecMulVec_mul]
      simp only [vecMulVec_apply]
      have hsym : Gᵀ = G := by simpa using hG.isHermitian.eq
      rw [← mulVec_transpose, hsym, pow_two]
    change (G * Core.K0 p t * G) i i = _ at hh
    simp only [Core.K0, Core.K, mul_sub, mul_one, sub_mul, mul_smul_comm,
      smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hgq,
      Core.E, diagonal_mul, mul_diagonal] at hh
    rw [mul_right_comm, Real.mul_self_sqrt (hα.1 i).le] at hh
    have hh' : (G * G) i i - α i * G i i =
        (G *ᵥ Core.q t) i ^ 2 / (p : ℝ) := by
      calc
        _ = 1 / (p : ℝ) * (G *ᵥ Core.q t) i ^ 2 := by linarith [hh]
        _ = _ := by ring
    rw [hgg] at hh'
    exact (div_eq_iff hp.ne').mp hh'.symm |>.trans (by ring)
  have hbound : (α i) ^ 2 * t i ≤
      2 * p * (α i * B + m * B ^ 2) + 2 * (B * Q) ^ 2 := by
    have hdqsq : ((D *ᵥ Core.q t) i) ^ 2 ≤ (B * Q) ^ 2 := by
      nlinarith [sq_abs ((D *ᵥ Core.q t) i), hDq,
        abs_nonneg ((D *ᵥ Core.q t) i), mul_nonneg hB hQ]
    have hh : (α i * Real.sqrt (t i)) ^ 2 ≤
        2 * (G *ᵥ Core.q t) i ^ 2 + 2 * ((D *ᵥ Core.q t) i) ^ 2 := by
      rw [hGq]
      nlinarith [sq_nonneg (α i * Real.sqrt (t i) + 2 * (D *ᵥ Core.q t) i)]
    rw [mul_pow, Real.sq_sqrt (ht i).le, hquad] at hh
    have hdib := mul_le_mul_of_nonneg_left (hdi i) (hα.1 i).le
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hDsq),
      mul_nonneg hp.le (sub_nonneg.mpr hdib)]
  by_cases hai : α i ≤ 1
  · exact hai.trans (le_add_of_nonneg_right (div_nonneg hC (ht i).le))
  · have hai : 1 < α i := lt_of_not_ge hai
    have hAC : (α i) ^ 2 * t i ≤ C * α i := by
      dsimp [C]
      have hc0 : 0 ≤ 2 * (p : ℝ) * m * B ^ 2 + 2 * (B * Q) ^ 2 := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hai.le) hc0]
    have haC : α i * t i ≤ C := by nlinarith [hα.1 i]
    have hau : α i ≤ C / t i := (le_div_iff₀ (ht i)).mpr haC
    linarith

lemma exp_vector_analytic {m : ℕ} (a : Fin m → ℝ) :
    AnalyticAt ℝ (fun b : Fin m → ℝ => fun i => Real.exp (b i)) a := by
  apply AnalyticAt.pi
  intro i
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).analyticAt a).rexp'

lemma core_exp_analytic {p m : ℕ} (t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ)) (a : Fin m → ℝ) :
    AnalyticAt ℝ (fun b : Fin m → ℝ => Core.G (Core.K0 p t) (fun i => Real.exp (b i))) a := by
  have hK := (FixedPoints.Proofs.Core.G_loewner_bounds.kernel_bounds p t ht hs).2.1
  exact (FixedPoints.Core.G_analytic ⟨Core.K0 p t, hK.isHermitian⟩
    (fun i => Real.exp (a i)) hK (fun i => Real.exp_pos _)).comp_of_eq
      (analyticAt_const.prod (exp_vector_analytic a)) rfl

lemma logmap_analytic {p m : ℕ} (t n r : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i) (a : Fin m → ℝ) :
    AnalyticAt ℝ (logmap (Core.K0 p t) n r) a := by
  apply AnalyticAt.pi
  intro i
  have he := analyticAt_pi_iff.mp (exp_vector_analytic a) i
  have hg := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (core_exp_analytic t ht hs a) i) i
  have hd : 0 < (r i - 1) * Real.exp (a i) +
      Core.G (Core.K0 p t) (fun j => Real.exp (a j)) i i := by
    apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hr i)) (Real.exp_pos _).le)
    exact (Real.exp_pos _).trans_le (FixedPoints.Core.G_diag_bounds t _ ht hs (fun j => Real.exp_pos _) i).1
  have hT := ((analyticAt_const (v := n i)).mul he).div ((analyticAt_const.mul he).add hg) hd.ne'
  exact (analyticAt_log (outer_pos t n r (fun j => Real.exp (a j)) ht hs hn hr
    (fun j => Real.exp_pos _) i)).comp_of_eq hT rfl

lemma coordinate_bound {p m : ℕ} [NeZero m] (t n r : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i) (a b : Fin m → ℝ) (i : Fin m) :
    |logmap (Core.K0 p t) n r a i - logmap (Core.K0 p t) n r b i| ≤
      coordinateRate p t r i * ‖a - b‖ := by
  have hder (s : ℝ) := outer_path_derivative t n r b (a - b) ht hs hn hr s i
  choose v hv hb using hder
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hv s).hasDerivWithinAt)
    (fun s _ => show ‖v s‖ ≤ coordinateRate p t r i * ‖a - b‖ by
      simpa only [Real.norm_eq_abs, coordinateRate] using hb s)
  have he1 : (fun j => b j + (1 : ℝ) * (a - b) j) = a := by
    funext j
    simp only [one_mul, Pi.sub_apply]
    ring
  have he0 : (fun j => b j + (0 : ℝ) * (a - b) j) = b := by simp
  simpa only [he1, he0, Real.norm_eq_abs] using h

lemma partial_contraction {p m : ℕ} [NeZero m] (t n r : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i) (j : Fin m)
    (hsmall : ∀ i, i ≠ j → coordinateRate p t r i < 1) :
    ∃ q : NNReal, q < 1 ∧ LipschitzWith q
      (fun a : Fin m → ℝ => fun i => if i = j then 0 else logmap (Core.K0 p t) n r a i) := by
  classical
  let R : Fin m → ℝ := fun i => if i = j then 0 else coordinateRate p t r i
  have hR (i) : 0 ≤ R i := by
    dsimp [R]
    split_ifs
    · exact le_rfl
    · exact rate_nonneg t r ht hs hr i
  let Q : ℝ := sSup (Set.range R)
  have hRQ (i) : R i ≤ Q := le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  have hQ : 0 ≤ Q := (hR j).trans (hRQ j)
  have hQlt : Q < 1 := by
    apply (Set.finite_range R).csSup_lt_iff (Set.range_nonempty R)|>.mpr
    rintro _ ⟨i, rfl⟩
    dsimp [R]
    split_ifs with h
    · norm_num
    · exact hsmall i h
  refine ⟨⟨Q, hQ⟩, hQlt, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hQ (norm_nonneg _))).mpr
  intro i
  by_cases hi : i = j
  · simp only [hi, if_pos, Pi.sub_apply, sub_self, norm_zero]
    exact mul_nonneg hQ (norm_nonneg _)
  · simp only [Pi.sub_apply, if_neg hi, Real.norm_eq_abs]
    exact (coordinate_bound t n r ht hs hn hr a b i).trans
      (mul_le_mul_of_nonneg_right (by simpa only [R, if_neg hi] using hRQ i) (norm_nonneg _))

theorem solution :
    ∀ (p k : ℕ) (t : Fin k → ℝ) (r : Fin k → ℕ),
  (∀ i, 0 < t i) →
  (∑ i, t i) < (p : ℝ) →
  ({i : Fin k |
    (r i : ℝ) - 1 ≤
      ((1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) *
        (1 + t i / ((p : ℝ) - ∑ j, t j))} : Set (Fin k)).Subsingleton →
  ∀ n : Fin k → ℝ, (∀ i, 0 < n i) →
    {α : Fin k → ℝ |
      Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) α}.Finite := by
  classical
  intro p k t r ht hs hpartial n hn
  by_cases hk : k = 0
  · subst k
    exact Set.toFinite _
  letI : NeZero k := ⟨hk⟩
  obtain ⟨he, hμ, hκ⟩ := parameters t ht hs
  obtain ⟨j, hj⟩ : ∃ j : Fin k, ∀ i, i ≠ j →
      ((1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) *
        (1 + t i / ((p : ℝ) - ∑ l, t l)) < (r i : ℝ) - 1 := by
    by_cases hb : ∃ j : Fin k, (r j : ℝ) - 1 ≤
        ((1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) *
          (1 + t j / ((p : ℝ) - ∑ l, t l))
    · obtain ⟨j, hj⟩ := hb
      refine ⟨j, fun i hi => lt_of_not_ge fun h => hi (hpartial h hj)⟩
    · refine ⟨0, fun i _ => lt_of_not_ge fun h => hb ⟨i, h⟩⟩
  let R : Fin k → ℝ := Function.update (fun i => (r i : ℝ)) j 1
  have hRi (i : Fin k) (hi : i ≠ j) : R i = (r i : ℝ) := Function.update_of_ne hi _ _
  have hR : ∀ i, 1 ≤ R i := by
    intro i
    by_cases hi : i = j
    · subst i
      simp [R]
    · rw [hRi i hi]
      have h := (mul_pos hμ (hκ i)).trans (hj i hi)
      linarith
  have hsmall : ∀ i, i ≠ j → coordinateRate p t R i < 1 := by
    intro i hi
    unfold coordinateRate
    rw [hRi i hi]
    have hd : 0 < (r i : ℝ) - 1 := (mul_pos hμ (hκ i)).trans (hj i hi)
    apply (div_lt_one (add_pos hd (hκ i))).mpr
    nlinarith [hj i hi]
  let F : (Fin k → ℝ) → (Fin k → ℝ) :=
    fun a i => if i = j then 0 else logmap (Core.K0 p t) n R a i
  obtain ⟨q, hq, hFl⟩ := partial_contraction t n R ht hs hn hR j hsmall
  have hFa : ∀ a, AnalyticAt ℝ F a := by
    intro a
    apply AnalyticAt.pi
    intro i
    by_cases hi : i = j
    · simpa only [F, if_pos hi] using (analyticAt_const : AnalyticAt ℝ (fun _ : Fin k → ℝ => (0 : ℝ)) a)
    · simpa only [F, if_neg hi] using analyticAt_pi_iff.mp (logmap_analytic t n R ht hs hn hR a) i
  obtain ⟨g, hgr, hgl, hga⟩ := inverse_contraction F q hq hFl hFa
  let b : ℝ → (Fin k → ℝ) := fun y => g (Pi.single j y)
  have hba (y : ℝ) : AnalyticAt ℝ b y :=
    (hga _).comp ((ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) j).analyticAt y)
  have hbj (y : ℝ) : b y j = y := by
    have h := congrFun (hgr (Pi.single j y)) j
    simpa only [Pi.sub_apply, F, ↓reduceIte, sub_zero, Pi.single_eq_same] using h
  have hparam (α : Fin k → ℝ)
      (hα : Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) α) :
      b (Real.log (α j)) = fun i => Real.log (α i) := by
    have hexp : (fun i => Real.exp (Real.log (α i))) = α :=
      funext fun i => Real.exp_log (hα.1 i)
    have hH : (fun i => Real.log (α i)) - F (fun i => Real.log (α i)) =
        Pi.single j (Real.log (α j)) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [F]
      · have hT : Core.T (Core.K0 p t) n R α i = α i := by
          dsimp only [Core.T]
          rw [hRi i hi, hα.2 i]
          exact mul_div_cancel_left₀ (α i) (hn i).ne'
        simp only [Pi.sub_apply, F, if_neg hi, logmap, hexp, hT, sub_self,
          Pi.single_eq_of_ne hi]
    have h := hgl (fun i => Real.log (α i))
    rw [hH] at h
    exact h
  let f : ℝ → ℝ := fun y => (r j - 1 : ℝ) * Real.exp y +
    Core.G (Core.K0 p t) (fun i => Real.exp (b y i)) j j - n j
  have hfa (y : ℝ) : AnalyticAt ℝ f y := by
    have hg := (core_exp_analytic t ht hs (b y)).comp (hba y)
    have hgj := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hg j) j
    exact ((analyticAt_const.mul analyticAt_rexp).add hgj).sub analyticAt_const
  have hfne : ∃ y, f y ≠ 0 := by
    let c : ℝ := (r j : ℝ) + (1 + t j / ((p : ℝ) - ∑ l, t l))
    have hc : 0 < c := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (hκ j)
    let a : ℝ := n j / (2 * c)
    have ha : 0 < a := div_pos (hn j) (mul_pos (by norm_num) hc)
    refine ⟨Real.log a, ne_of_lt ?_⟩
    have hbound := sharp_bound t (fun i => Real.exp (b (Real.log a) i)) ht hs
      (fun i => Real.exp_pos _) j
    rw [hbj, Real.exp_log ha] at hbound
    have hca : c * a = n j / 2 := by dsimp [a]; field_simp
    dsimp only [f]
    rw [Real.exp_log ha]
    dsimp only [c] at hca
    nlinarith [hn j]
  obtain ⟨U, hU⟩ := roots_bounded t n r ht hs hn
  let c : ℝ := (r j : ℝ) + (1 + t j / ((p : ℝ) - ∑ l, t l))
  have hc : 0 < c := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (hκ j)
  let lo : ℝ := n j / c
  have hlo : 0 < lo := div_pos (hn j) hc
  have hfinite := finite_analytic_zeros f hfa hfne (Real.log lo) (Real.log (max 1 (U j)))
  apply Set.Finite.of_injOn (f := fun α : Fin k → ℝ => Real.log (α j)) (t := {y | f y = 0} ∩ Set.Icc (Real.log lo) (Real.log (max 1 (U j)))) ?_ ?_ hfinite
  · intro α hα
    have hα' : Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) α := hα
    have hbound := sharp_bound t α ht hs hα'.1 j
    have hloj : lo ≤ α j := by
      apply (div_le_iff₀ hc).mpr
      dsimp only [c]
      nlinarith [hα'.2 j, hα'.1 j]
    refine ⟨?_, ?_, ?_⟩
    · change f (Real.log (α j)) = 0
      dsimp only [f]
      rw [hparam α hα', Real.exp_log (hα'.1 j)]
      simp only [Real.exp_log (hα'.1 _)]
      exact sub_eq_zero.mpr (hα'.2 j)
    · exact Real.log_le_log hlo hloj
    · exact Real.log_le_log (hα'.1 j) ((hU α hα' j).trans (le_max_right _ _))
  · intro α hα β hβ heq
    dsimp only at heq
    have hab : (fun i => Real.log (α i)) = fun i => Real.log (β i) := by
      rw [← hparam α hα, ← hparam β hβ, heq]
    funext i
    have h := congrArg (fun a : Fin k → ℝ => Real.exp (a i)) hab
    simpa only [Real.exp_log (hα.1 i), Real.exp_log (hβ.1 i)] using h

end FixedPoints.Proofs.PartialCoreFinite.finiteness_of_core_roots_under_partial
