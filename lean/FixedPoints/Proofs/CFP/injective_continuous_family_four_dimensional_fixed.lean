import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.FPC.centered_isotropy_equal_length_fixed_points
import FixedPoints.Cards.CFP.admissibility_four_point_branch
import FixedPoints.Cards.CFP.sum_difference_conic_identity
open Matrix
open scoped Matrix.Norms.Elementwise
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.injective_continuous_family_four_dimensional_fixed

noncomputable def vfun (u : ℝ) : ℝ := (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3

lemma vfun_def (u : ℝ) : vfun u = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 := rfl

noncomputable def xfun (u : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![u, Real.sqrt (1 - u ^ 2); u, -Real.sqrt (1 - u ^ 2);
     -vfun u, Real.sqrt (1 - vfun u ^ 2); -vfun u, -Real.sqrt (1 - vfun u ^ 2)]

lemma branch_data (u : ℝ) (hu : u ∈ Set.Icc (1 / 3 : ℝ) 1) :
    vfun u ∈ Set.Icc (1 / 3 : ℝ) 1 ∧
    0 ≤ 1 - u ^ 2 ∧ 0 ≤ 1 - vfun u ^ 2 ∧
    3 * u ^ 2 + 2 * u * vfun u + 3 * vfun u ^ 2 = 4 := by
  have h := FixedPoints.CFP.admissibility_four_point_branch u (vfun u)
    (Real.sqrt (1 - u ^ 2)) (Real.sqrt (1 - vfun u ^ 2)) (xfun u)
    hu rfl rfl rfl rfl
  have hc := FixedPoints.CFP.sum_difference_conic_identity u (vfun u)
    (u + vfun u) (u - vfun u) hu rfl rfl rfl
  exact ⟨h.1, h.2.2.1.1, h.2.2.2.1.1, by nlinarith [hc]⟩

lemma gram_eq (u : ℝ) (hu : u ∈ Set.Icc (1 / 3 : ℝ) 1) :
    CFP.R u = xfun u * (xfun u)ᵀ := by
  obtain ⟨hv, ha, hb, hc⟩ := branch_data u hu
  have ha2 := Real.sq_sqrt ha
  have hb2 := Real.sq_sqrt hb
  have hw := Real.sqrt_mul ha (1 - vfun u ^ 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CFP.R, ← vfun_def, xfun, Matrix.mul_apply, Fin.sum_univ_two, hw] <;>
    nlinarith [ha2, hb2]

lemma family_fixed (u : ℝ) (hu : u ∈ Set.Icc (1 / 3 : ℝ) 1) :
    CFP.R u ∈ CFP.CorrelationMatrices 4 ∧ (CFP.R u).rank = 2 ∧
    (∀ i : Fin 4, 0 < rowLen (CFP.R u) i) ∧
    CFP.C (CFP.R u) = CFP.R u ∧ CFP.R u ∈ FixedPointSet 4 := by
  obtain ⟨hv, ha, hb, hc⟩ := branch_data u hu
  have ha2 := Real.sq_sqrt ha
  have hb2 := Real.sq_sqrt hb
  have hrows : ∀ i : Fin 4, ∑ j : Fin 2, xfun u i j ^ 2 = 1 := by
    intro i
    fin_cases i <;> simp [xfun, Fin.sum_univ_two] <;> nlinarith [ha2, hb2]
  have hiso : (xfun u)ᵀ * H 4 * xfun u =
      (u + vfun u) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [xfun, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply] <;> nlinarith [ha2, hb2, hc]
  have hlam : 0 < (u + vfun u) ^ 2 := by
    have hpos : 0 < u + vfun u := by linarith [hu.1, hv.1]
    positivity
  have h := FixedPoints.FPC.centered_isotropy_equal_length_fixed_points
    4 2 (by norm_num) (by norm_num) (xfun u) (CFP.R u) hrows (gram_eq u hu)
  obtain ⟨hsym, hdom, hlen, hfix, hrank, hsq⟩ := h.1 _ hlam hiso
  have hxr : (xfun u).rank = 2 := by
    apply Nat.le_antisymm (Matrix.rank_le_width _)
    have hle := Matrix.rank_mul_le_left (xfun u) (xfun u)ᵀ
    rw [← gram_eq u hu, hrank] at hle
    exact hle
  exact ⟨⟨hdom.1, hdom.2.1⟩, hrank, hlen, hfix,
    ((h.2.2 hxr).2 ⟨_, hlam, hiso⟩).1⟩


lemma family_continuous : Continuous CFP.R := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [CFP.R] <;> fun_prop

lemma family_inj : Set.InjOn CFP.R (Set.Icc (1 / 3 : ℝ) 1) := by
  intro a ha b hb hab
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) hab
  change 2 * a ^ 2 - 1 = 2 * b ^ 2 - 1 at he
  exact (sq_eq_sq₀ (by linarith [ha.1]) (by linarith [hb.1])).mp (by linarith)

lemma interior_radicands (t : ℝ) (ht : t ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    0 < 12 - 8 * t ^ 2 ∧ 0 < 1 - t ^ 2 ∧ 0 < 1 - vfun t ^ 2 := by
  obtain ⟨hv, ha, hb, hc⟩ := branch_data t ⟨ht.1.le, ht.2.le⟩
  have ht0 : 0 < t := by linarith [ht.1]
  have ha' : 0 < 1 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1 + t by linarith)]
  have hvlt : vfun t < 1 := by
    by_contra hn
    have hvone : vfun t = 1 := le_antisymm hv.2 (le_of_not_gt hn)
    rw [hvone] at hc
    nlinarith [sq_nonneg (t - 1 / 3), ht.1]
  refine ⟨by linarith, ha', ?_⟩
  nlinarith [mul_pos (sub_pos.mpr hvlt) (show 0 < 1 + vfun t by linarith [hv.1])]

lemma family_analytic (t : ℝ) (ht : t ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    AnalyticAt ℝ CFP.R t := by
  obtain ⟨hr, ha, hb⟩ := interior_radicands t ht
  have hrad : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : ℝ => 12 - 8 * x ^ 2) := by
    fun_prop
  have hv : ContDiffAt ℝ (⊤ : WithTop ℕ∞) vfun t :=
    (contDiffAt_id.neg.add (hrad.contDiffAt.sqrt hr.ne')).div_const 3
  have hw : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun x : ℝ => Real.sqrt ((1 - x ^ 2) * (1 - vfun x ^ 2))) t :=
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).mul
      (contDiffAt_const.sub (hv.pow 2))).sqrt (mul_pos ha hb).ne'
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [CFP.R, ← vfun_def] <;> fun_prop

lemma family_deriv_inj (t : ℝ) (ht : t ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    Function.Injective (fderiv ℝ CFP.R t) := by
  let e : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) 0)
  have he : (e ∘ CFP.R) = (fun x : ℝ => 2 * x ^ 2 - 1) := rfl
  have hd : HasDerivAt (fun x : ℝ => 2 * x ^ 2 - 1) (4 * t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul 2).sub_const 1 using 1 <;>
      simp only [id_eq, Pi.pow_apply] <;> ring
  have hfd : HasFDerivAt CFP.R (fderiv ℝ CFP.R t) t :=
    (family_analytic t ht).differentiableAt.hasFDerivAt
  have hc : HasFDerivAt (e ∘ CFP.R) (e.comp (fderiv ℝ CFP.R t)) t :=
    e.hasFDerivAt.comp t hfd
  rw [he] at hc
  have hlin := hc.unique hd.hasFDerivAt
  intro a b hab
  have hab' := congrArg e hab
  have hval (z : ℝ) : e (fderiv ℝ CFP.R t z) = z * (4 * t) := by
    have hz := congrArg (fun L : ℝ →L[ℝ] ℝ => L z) hlin
    change e (fderiv ℝ CFP.R t z) = z • (4 * t) at hz
    exact hz
  rw [hval a, hval b] at hab'
  exact mul_right_cancel₀ (by linarith [ht.1] : (4 * t : ℝ) ≠ 0) hab'

lemma recover (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt ((CFP.R t 0 1 + 1) / 2) = t := by
  change Real.sqrt ((2 * t ^ 2 - 1 + 1) / 2) = t
  rw [show (2 * t ^ 2 - 1 + 1) / 2 = t ^ 2 by ring]
  exact Real.sqrt_sq ht

lemma family_embedding :
    Topology.IsEmbedding (fun t : Set.Ioo (1 / 3 : ℝ) 1 => CFP.R t) := by
  let g : Matrix (Fin 4) (Fin 4) ℝ → ℝ := fun M => Real.sqrt ((M 0 1 + 1) / 2)
  have hg : Continuous g := by fun_prop
  have hcomp : (g ∘ (fun t : Set.Ioo (1 / 3 : ℝ) 1 => CFP.R t)) =
      (fun t : Set.Ioo (1 / 3 : ℝ) 1 => (t : ℝ)) := by
    funext t
    exact recover t (by linarith [t.property.1])
  apply Topology.IsEmbedding.of_comp (family_continuous.comp continuous_subtype_val) hg
  change Topology.IsEmbedding (g ∘ (fun t : Set.Ioo (1 / 3 : ℝ) 1 => CFP.R t))
  rw [hcomp]
  exact Topology.IsEmbedding.subtypeVal

lemma fixed_uncountable : ¬ (FixedPointSet 4).Countable := by
  intro h
  have hm : Set.MapsTo CFP.R (Set.Icc (1 / 3 : ℝ) 1) (FixedPointSet 4) :=
    fun t ht => (family_fixed t ht).2.2.2.2
  have hc := hm.countable_of_injOn family_inj h
  have hz := hc.measure_zero MeasureTheory.volume
  rw [Real.volume_Icc] at hz
  norm_num at hz

theorem solution :
    ∀ u : ℝ, u ∈ Set.Icc (1 / 3 : ℝ) 1 →
  CFP.R u ∈ CFP.CorrelationMatrices 4 ∧
  (CFP.R u).rank = 2 ∧
  (∀ i : Fin 4, 0 < rowLen (CFP.R u) i) ∧
  CFP.C (CFP.R u) = CFP.R u ∧
  ContinuousOn CFP.R (Set.Icc (1 / 3 : ℝ) 1) ∧
  Set.InjOn CFP.R (Set.Icc (1 / 3 : ℝ) 1) ∧
  (∀ t ∈ Set.Ioo (1 / 3 : ℝ) 1,
    AnalyticAt ℝ CFP.R t ∧ Function.Injective (fderiv ℝ CFP.R t)) ∧
  Topology.IsEmbedding (fun t : Set.Ioo (1 / 3 : ℝ) 1 => CFP.R t) ∧
  ¬ (FixedPointSet 4).Countable := by
  intro u hu
  have h := family_fixed u hu
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, family_continuous.continuousOn,
    family_inj, fun t ht => ⟨family_analytic t ht, family_deriv_inj t ht⟩,
    family_embedding, fixed_uncountable⟩

end FixedPoints.Proofs.CFP.injective_continuous_family_four_dimensional_fixed
