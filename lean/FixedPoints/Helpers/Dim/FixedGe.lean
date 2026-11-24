import Mathlib
import FixedPoints.Defs
import FixedPoints.SemialgDim
import FixedPoints.Helpers.Dim.Basic
import FixedPoints.Cards.CorankTwo.R_fixed
import FixedPoints.Cards.CorankTwo.exists_of_fixed

open Matrix
open FixedPoints.SemialgDim

namespace FixedPoints.Helpers.Dim

open Filter Topology
open CorankTwo

namespace AuxFixedGe


lemma reconstructed_mem {p : ℕ} (hp : 3 ≤ p) (v : Fin p → ℝ)
    (hv : Admissible v) : matVec (R v) ∈ fixedSet p := by
  obtain ⟨hfixed, hrank, hrel⟩ := R_fixed hp v hv
  have hdiag := hfixed.1.2.1
  refine ⟨R v, ⟨hfixed, ?_, hrank⟩, rfl⟩
  intro i j
  simp [rowLen, rowLenSq, hrel, hdiag, smul_eq_mul]

noncomputable def base (n : ℕ) : Fin (n + 3) → ℝ :=
  fun i => if i = 0 then Real.sqrt 2 / 2 else if i = 1 then -(Real.sqrt 2 / 2) else 0

lemma base_sum (n : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (base n i) = f (Real.sqrt 2 / 2) + f (-(Real.sqrt 2 / 2)) := by
  classical
  simp only [base, apply_ite f]
  simp [Finset.sum_ite, hf, Finset.filter_eq']

lemma base_admissible (n : ℕ) : Admissible (base n) := by
  have ht : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simpa using base_sum n id rfl
  · rw [base_sum n (fun x => x ^ 2) (by norm_num)]
    nlinarith
  · rw [base_sum n (fun x => x ^ 3) (by norm_num)]
    ring

lemma alpha_den_pos {p : ℕ} (hp : 3 ≤ p) (v : Fin p → ℝ) :
    0 < 4 * (p : ℝ) + p * μ4 v - 9 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : 0 ≤ μ4 v := Finset.sum_nonneg (fun i _ => by positivity)
  have hpm : 0 ≤ (p : ℝ) * μ4 v := mul_nonneg (by positivity) hm
  linarith

lemma alpha_ne {p : ℕ} (hp : 3 ≤ p) (v : Fin p → ℝ) : α v ≠ 0 := by
  apply div_ne_zero
  · have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  · exact (alpha_den_pos hp v).ne'

noncomputable def moment {p : ℕ} (m : ℕ) (v : Fin p → ℝ) : ℝ := ∑ i, v i ^ m

lemma moment_deriv {p : ℕ} (m : ℕ) (v w : Fin p → ℝ) :
    fderiv ℝ (moment m) v w = ∑ i, (m : ℝ) * v i ^ (m - 1) * w i := by
  have hd := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hasFDerivAt_apply (𝕜 := ℝ) i v).pow m)
  rw [show moment m = (fun x : Fin p → ℝ => ∑ i, x i ^ m) from rfl, hd.fderiv]
  simp

noncomputable def psi (n : ℕ) (v : Fin (n + 3) → ℝ) : Fin (n + 3) → ℝ :=
  fun i => if i = 0 then moment 1 v else if i = 1 then moment 2 v
    else if i = 2 then moment 3 v else R v 0 i

lemma R_entry {p : ℕ} (v : Fin p → ℝ) (i j : Fin p) (hij : i ≠ j) :
    R v i j = α v * (-(v i * v j) + (1 / 2 : ℝ) * (v i ^ 2 + v j ^ 2)
      + (μ4 v / 4 - 9 / (4 * p))) := by
  simp [R, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    hij, vecMulVec, ones, onesMat, smul_eq_mul]
  left
  ring

lemma alpha_smooth {p : ℕ} (hp : 3 ≤ p) : ContDiff ℝ ⊤ (@α p) := by
  unfold α μ4
  apply ContDiff.div (by fun_prop) (by fun_prop)
  intro v
  exact (alpha_den_pos hp v).ne'

lemma R_entry_smooth {p : ℕ} (hp : 3 ≤ p) (i j : Fin p) :
    ContDiff ℝ ⊤ (fun v : Fin p → ℝ => R v i j) := by
  have ha := alpha_smooth hp
  simp only [R, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    smul_eq_mul, vecMulVec, Matrix.of_apply]
  unfold μ4
  fun_prop

lemma psi_smooth (n : ℕ) : ContDiff ℝ ⊤ (psi n) := by
  apply contDiff_pi.mpr
  intro i
  dsimp only [psi]
  split_ifs
  all_goals first | exact R_entry_smooth (by omega) _ _ | unfold moment; fun_prop


lemma base_weight (n m : ℕ) (hm : 0 < m) (w : Fin (n + 3) → ℝ) :
    ∑ i, base n i ^ m * w i =
      (Real.sqrt 2 / 2) ^ m * w 0 + (-(Real.sqrt 2 / 2)) ^ m * w 1 := by
  classical
  simp only [base, ite_pow, ite_mul]
  simp [Finset.sum_ite, Finset.filter_eq', zero_pow (by omega : m ≠ 0)]

lemma base_moment_deriv (n m : ℕ) (hm : 2 ≤ m) (w : Fin (n + 3) → ℝ) :
    fderiv ℝ (moment m) (base n) w =
      (m : ℝ) * ((Real.sqrt 2 / 2) ^ (m - 1) * w 0 +
        (-(Real.sqrt 2 / 2)) ^ (m - 1) * w 1) := by
  rw [moment_deriv]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, base_weight n (m - 1) (by omega) w]

lemma alpha_deriv_zero {p : ℕ} (hp : 3 ≤ p) (v w : Fin p → ℝ)
    (hw : fderiv ℝ (@μ4 p) v w = 0) : fderiv ℝ (@α p) v w = 0 := by
  let g : ℝ → ℝ := fun q => 4 * (p : ℝ) / (4 * p + p * q - 9)
  have hg : DifferentiableAt ℝ g (μ4 v) := by
    dsimp [g]
    fun_prop (disch := exact (alpha_den_pos hp v).ne')
  have hm : DifferentiableAt ℝ (@μ4 p) v := by unfold μ4; fun_prop
  have he : @α p = g ∘ μ4 := rfl
  rw [he, fderiv_comp v hg hm]
  simp [hw]

lemma R_deriv_tail (n : ℕ) (w : Fin (n + 3) → ℝ)
    (h0 : w 0 = 0) (h1 : w 1 = 0) (j : Fin (n + 3)) (hj : 3 ≤ j.val) :
    fderiv ℝ (fun v : Fin (n + 3) → ℝ => R v 0 j) (base n) w =
      -(α (base n) * (Real.sqrt 2 / 2)) * w j := by
  have hj0 : j ≠ 0 := by intro h; subst j; simp at hj
  have hj1 : j ≠ 1 := by intro h; subst j; simp at hj
  have hm : fderiv ℝ (@μ4 (n + 3)) (base n) w = 0 := by
    change fderiv ℝ (moment 4) (base n) w = 0
    rw [base_moment_deriv n 4 (by omega) w, h0, h1]
    ring
  have ha := alpha_deriv_zero (by omega : 3 ≤ n + 3) (base n) w hm
  have d0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (n + 3)) (base n)
  have dj := hasFDerivAt_apply (𝕜 := ℝ) j (base n)
  have dm : HasFDerivAt (@μ4 (n + 3)) (fderiv ℝ μ4 (base n)) (base n) := by
    apply DifferentiableAt.hasFDerivAt
    unfold μ4
    fun_prop
  have da := (alpha_smooth (by omega : 3 ≤ n + 3)).differentiable
    (by simp : (⊤ : WithTop ℕ∞) ≠ 0) |>.differentiableAt (x := base n) |>.hasFDerivAt
  have db := ((d0.mul dj).neg.add (((d0.pow 2).add (dj.pow 2)).const_mul (1 / 2 : ℝ))).add
    ((dm.const_mul (1 / 4 : ℝ)).sub_const (9 / (4 * (n + 3 : ℕ) : ℝ)))
  have hd := da.mul db
  simp only [Pi.mul_def, Pi.add_def, Pi.neg_def] at hd
  have he : (fun v : Fin (n + 3) → ℝ => R v 0 j) =
      (fun v => α v * (-(v 0 * v j) + (1 / 2 : ℝ) * (v 0 ^ 2 + v j ^ 2) +
        ((1 / 4 : ℝ) * μ4 v - 9 / (4 * (n + 3 : ℕ) : ℝ)))) := by
    funext v
    rw [R_entry v 0 j hj0.symm]
    ring
  rw [he, hd.fderiv]
  simp [hm, ha, h0, base, hj0, hj1]
  ring



lemma two_mod_add_three (n : ℕ) : 2 % (n + 3) = 2 :=
  Nat.mod_eq_of_lt (by omega)

lemma idx_two_val (n : ℕ) : (2 : Fin (n + 3)).val = 2 := by
  change 2 % (n + 3) = 2
  exact Nat.mod_eq_of_lt (by omega)

lemma idx_two_ne_zero (n : ℕ) : (2 : Fin (n + 3)) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  norm_num only [idx_two_val, Fin.val_zero] at h'

lemma idx_two_ne_one (n : ℕ) : (2 : Fin (n + 3)) ≠ 1 := by
  intro h
  have h' := congrArg Fin.val h
  have hv : (1 : Fin (n + 3)).val = 1 := by simp
  rw [idx_two_val, hv] at h'
  norm_num at h'

attribute [local simp] two_mod_add_three idx_two_val idx_two_ne_zero idx_two_ne_one

lemma psi_deriv_injective (n : ℕ) :
    Function.Injective (fderiv ℝ (psi n) (base n)) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have hd : DifferentiableAt ℝ (psi n) (base n) :=
    (psi_smooth n).differentiable (by simp) |>.differentiableAt
  have hc (i : Fin (n + 3)) :
      fderiv ℝ (fun v => psi n v i) (base n) w = 0 := by
    rw [fderiv_apply hd]
    simp [hw]
  have hm2 : fderiv ℝ (moment 2) (base n) w = 0 := by simpa [psi] using hc 1
  have hm3 : fderiv ℝ (moment 3) (base n) w = 0 := by simpa [psi] using hc 2
  rw [base_moment_deriv n 2 (by omega) w] at hm2
  rw [base_moment_deriv n 3 (by omega) w] at hm3
  norm_num [div_pow, Real.sq_sqrt, neg_sq] at hm2 hm3
  have ht : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have he : w 0 = w 1 := by
    apply mul_left_cancel₀ ht
    linarith [hm2]
  have h0 : w 0 = 0 := by linarith
  have h1 : w 1 = 0 := by linarith
  have htail (j : Fin (n + 3)) (hj : 3 ≤ j.val) : w j = 0 := by
    have hj0 : j ≠ 0 := by intro h; subst j; simp at hj
    have hj1 : j ≠ 1 := by intro h; subst j; simp at hj
    have hj2 : j ≠ 2 := by intro h; subst j; simp at hj
    have hjd : fderiv ℝ (fun v : Fin (n + 3) → ℝ => R v 0 j) (base n) w = 0 := by
      simpa only [psi, ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hj2] using hc j
    rw [R_deriv_tail n w h0 h1 j hj] at hjd
    exact (mul_eq_zero.mp hjd).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero (alpha_ne (by omega) _) (div_ne_zero ht (by norm_num))))
  have hsum : ∑ i, w i = 0 := by
    have h : fderiv ℝ (moment 1) (base n) w = 0 := by simpa [psi] using hc 0
    simpa [moment_deriv] using h
  have hother (i : Fin (n + 3)) (hi : i ≠ 2) : w i = 0 := by
    by_cases hi0 : i = 0
    · simpa [hi0] using h0
    by_cases hi1 : i = 1
    · simpa [hi1] using h1
    exact htail i (by
      have hval0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hval1 : i.val ≠ 1 := by
        intro h
        apply hi1
        apply Fin.ext
        simpa only [Fin.val_one] using h
      have hval2 : i.val ≠ 2 := by
        intro h
        apply hi
        apply Fin.ext
        simpa only [idx_two_val] using h
      omega)
  have h2 : w 2 = 0 := by
    rw [Finset.sum_eq_single (2 : Fin (n + 3)) (by
      intro i _ hi
      exact hother i hi) (by simp)] at hsum
    exact hsum
  ext i
  by_cases hi : i = 2
  · simpa [hi] using h2
  · exact hother i hi


def tailCoord (n : ℕ) : Fin n ↪ Fin (n + 3) × Fin (n + 3) where
  toFun k := (0, ⟨k.val + 3, by omega⟩)
  inj' := by
    intro a b h
    have h' := congrArg (fun ij : Fin (n + 3) × Fin (n + 3) => ij.2.val) h
    apply Fin.ext
    dsimp at h'
    omega

noncomputable def slice (n : ℕ) (x : Fin n → ℝ) : Fin (n + 3) → ℝ :=
  fun i => if h : 3 ≤ i.val then x ⟨i.val - 3, by omega⟩ else psi n (base n) i

lemma slice_continuous (n : ℕ) : Continuous (slice n) := by
  apply continuous_pi
  intro i
  dsimp only [slice]
  split_ifs <;> fun_prop

lemma slice_base (n : ℕ) :
    slice n (coordProj (tailCoord n) (matVec (R (base n)))) = psi n (base n) := by
  ext i
  by_cases hi : 3 ≤ i.val
  · have hi0 : i ≠ 0 := by intro h; subst i; simp at hi
    have hi1 : i ≠ 1 := by intro h; subst i; simp at hi
    have hi2 : i ≠ 2 := by intro h; subst i; simp at hi
    have he : (⟨i.val - 3 + 3, by omega⟩ : Fin (n + 3)) = i := by
      apply Fin.ext
      change i.val - 3 + 3 = i.val
      omega
    rw [slice, dite_eq_left hi]
    change R (base n) 0 ⟨i.val - 3 + 3, _⟩ = psi n (base n) i
    rw [he]
    simp [psi, hi0, hi1, hi2]
  · simp [slice, hi]

lemma slice_range_subset (n : ℕ) :
    (slice n) ⁻¹' Set.range (psi n) ⊆ coordProj (tailCoord n) '' fixedSet (n + 3) := by
  rintro x ⟨v, hv⟩
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  have hb := base_admissible n
  have hadm : Admissible v := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [psi, slice, moment, hb.1] using h0
    · simpa [psi, slice, moment, hb.2.1] using h1
    · simpa [psi, slice, moment, hb.2.2] using h2
  refine ⟨matVec (R v), reconstructed_mem (by omega) v hadm, ?_⟩
  ext k
  let j : Fin (n + 3) := ⟨k.val + 3, by omega⟩
  have hj0 : j ≠ 0 := by simp [j, Fin.ext_iff]
  have hj1 : j ≠ 1 := by simp [j, Fin.ext_iff]
  have hj2 : j ≠ 2 := by simp [j, Fin.ext_iff]
  have he : (⟨j.val - 3, by dsimp [j]; omega⟩ : Fin n) = k := by
    apply Fin.ext
    dsimp [j]
    omega
  have h := congrFun hv j
  change R v 0 j = x k
  simpa [psi, slice, hj0, hj1, hj2, j] using h

lemma projection_interior (n : ℕ) :
    (interior (coordProj (tailCoord n) '' fixedSet (n + 3))).Nonempty := by
  let x := coordProj (tailCoord n) (matVec (R (base n)))
  have hd := (psi_smooth n).hasStrictFDerivAt (x := base n) (by simp)
  have hr : (fderiv ℝ (psi n) (base n)).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact LinearMap.injective_iff_surjective.mp (psi_deriv_injective n)
  have hn : Set.range (psi n) ∈ 𝓝 (psi n (base n)) := by
    rw [← hd.map_nhds_eq_of_surj hr]
    simpa only [Set.image_univ] using
      (Filter.image_mem_map (m := psi n) (Filter.univ_mem : Set.univ ∈ 𝓝 (base n)))
  have hs : (slice n) ⁻¹' Set.range (psi n) ∈ 𝓝 x := by
    apply (slice_continuous n).continuousAt.preimage_mem_nhds
    simpa only [x, slice_base] using hn
  exact ⟨x, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hs (slice_range_subset n))⟩

end AuxFixedGe

open AuxFixedGe


/-- The equal-length rank-`(p-2)` fixed points are nonempty and have coordinate dimension at least `p - 3`. -/
theorem fixedSet_dim_ge (p : ℕ) (hp : 3 ≤ p) :
    (fixedSet p).Nonempty ∧ p - 3 ≤ coordDim (fixedSet p) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by omega⟩
  refine ⟨⟨matVec (R (base n)), reconstructed_mem (by omega) _ (base_admissible n)⟩, ?_⟩
  simpa using le_coordDim (fixedSet (n + 3)) (tailCoord n) (projection_interior n)

end FixedPoints.Helpers.Dim
