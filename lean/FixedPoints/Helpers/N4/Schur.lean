import Mathlib
import FixedPoints.Helpers.N4.Small
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Helpers.N4.Basic

/-!
# The Schur complement coordinates

Four facts about `schur`, the Schur complement of the principal block of `corrOfVec v` on the
indices `0, 2`: the determinant of `corrOfVec v` factors through it; it is strictly differentiable
where `v 1 ^ 2 ≠ 1`; at a fixed point `v₀` of `coordMap` with `schur v₀ = 0` the composition
`schur ∘ coordMap` has strict derivative `0`; and at a point with `schur v₀ = 0` the derivative of
`schur` is onto (stated as: no nonzero linear combination of its three components vanishes).
-/

open Set FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Spectra FixedPoints.Helpers.N4Small

namespace FixedPoints.Helpers.N4Schur

open Matrix

lemma schur_det (v : Fin 6 → ℝ) (hv : v 1 ^ 2 ≠ 1) :
    (corrOfVec v).det = (1 - v 1 ^ 2) * (schur v 0 * schur v 2 - schur v 1 ^ 2) := by
  have hd : 1 - v 1 ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    corrOfVec, schur, Fin.succAbove]
  field_simp [hd]
  ring

lemma schur_contDiffAt (v : Fin 6 → ℝ) (hv : v 1 ^ 2 ≠ 1) :
    ContDiffAt ℝ 1 schur v := by
  have hd : 1 - v 1 ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  apply contDiffAt_pi.mpr
  intro k
  fin_cases k <;> norm_num [schur] <;> fun_prop (disch := exact hd)

lemma schur_strict (v : Fin 6 → ℝ) (hv : v 1 ^ 2 ≠ 1) :
    HasStrictFDerivAt schur (fderiv ℝ schur v) v :=
  (schur_contDiffAt v hv).hasStrictFDerivAt one_ne_zero

lemma coordMap_corr_domain (v : Fin 6 → ℝ) (hv : v ∈ coordDomain) :
    corrOfVec (coordMap v) = pearson (corrOfVec v) := by
  apply corr_offVec _ (pearson_symm _ (corr_symm v))
  intro i
  simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul, rowLen, rowLenSq]
  have hs := Real.sq_sqrt (hv i).le
  have hn := (Real.sqrt_pos.mpr (hv i)).ne'
  field_simp
  nlinarith only [hs]

lemma centering_psd_four : (H 4).PosSemidef := by
  have hh : (H 4) * (H 4)ᴴ = H 4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.conjTranspose_apply, Matrix.one_apply]
  simpa only [hh] using Matrix.posSemidef_self_mul_conjTranspose (H 4)

lemma pearson_psd (v : Fin 6 → ℝ) : (pearson (corrOfVec v)).PosSemidef := by
  have hs : (corrOfVec v)ᴴ = corrOfVec v := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (corr_symm v).eq
  have hp := centering_psd_four.conjTranspose_mul_mul_same (corrOfVec v)
  rw [hs] at hp
  have hq := hp.conjTranspose_mul_mul_same (diagonal (fun i => (rowLen (corrOfVec v) i)⁻¹))
  simpa only [pearson, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose] using hq

lemma schur_quadratic (m : Fin 6 → ℝ) (hm : m 1 ^ 2 ≠ 1) (a b : ℝ) :
    let z : Fin 4 → ℝ :=
      ![-((m 0 - m 1 * m 3) * a + (m 2 - m 1 * m 5) * b) / (1 - m 1 ^ 2),
        a, -((m 3 - m 1 * m 0) * a + (m 5 - m 1 * m 2) * b) / (1 - m 1 ^ 2), b]
    z ⬝ᵥ (corrOfVec m *ᵥ z) = a ^ 2 * schur m 0 + 2 * a * b * schur m 1 +
      b ^ 2 * schur m 2 := by
  have hd : 1 - m 1 ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
  dsimp
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, corrOfVec, schur]
  field_simp [hd]
  ring

lemma schur_coord_nonneg (v : Fin 6 → ℝ) (hv : v ∈ coordDomain)
    (hn : (coordMap v) 1 ^ 2 ≠ 1) (a b : ℝ) :
    0 ≤ a ^ 2 * schur (coordMap v) 0 + 2 * a * b * schur (coordMap v) 1 +
      b ^ 2 * schur (coordMap v) 2 := by
  rw [← schur_quadratic (coordMap v) hn a b, coordMap_corr_domain v hv]
  exact (pearson_psd v).dotProduct_mulVec_nonneg _

lemma schur_comp_strict (v₀ : Fin 6 → ℝ) (hv : v₀ ∈ coordDomain)
    (hfix : coordMap v₀ = v₀) (hn : v₀ 1 ^ 2 ≠ 1) (hz : schur v₀ = 0) :
    HasStrictFDerivAt (fun v => schur (coordMap v))
      (0 : (Fin 6 → ℝ) →L[ℝ] (Fin 3 → ℝ)) v₀ := by
  have hc : ContDiffAt ℝ 1 coordMap v₀ :=
    (FixedPoints.Helpers.N4Iterate.coordMap_analytic v₀ hv).contDiffAt
  have hs : ContDiffAt ℝ 1 schur (coordMap v₀) := by
    rw [hfix]
    exact schur_contDiffAt v₀ hn
  have hf : ContDiffAt ℝ 1 (fun v => schur (coordMap v)) v₀ := hs.comp v₀ hc
  have he : ∀ᶠ v in nhds v₀, v ∈ coordDomain ∧ (coordMap v) 1 ^ 2 ≠ 1 := by
    have hp : ContinuousAt (fun v => (coordMap v) 1 ^ 2) v₀ :=
      (continuousAt_pi.mp hc.continuousAt 1).pow 2
    have hedom : ∀ᶠ v in nhds v₀, v ∈ coordDomain :=
      coordinate_domain_open.mem_nhds hv
    exact hedom.and
      (hp.eventually_ne (by simpa only [hfix] using hn))
  let L := fderiv ℝ (fun v => schur (coordMap v)) v₀
  have hcomp (i : Fin 3) := hasFDerivAt_pi'.mp
    (hf.differentiableAt one_ne_zero).hasFDerivAt i
  have hzero (a b : ℝ) (z : Fin 6 → ℝ) :
      a ^ 2 * L z 0 + 2 * a * b * L z 1 + b ^ 2 * L z 2 = 0 := by
    have hmin : IsLocalMin (fun v => a ^ 2 * schur (coordMap v) 0 +
        2 * a * b * schur (coordMap v) 1 + b ^ 2 * schur (coordMap v) 2) v₀ := by
      filter_upwards [he] with v hv'
      simpa only [hfix, hz, Pi.zero_apply, mul_zero, add_zero] using
        schur_coord_nonneg v hv'.1 hv'.2 a b
    have hder := ((hcomp 0).const_mul (a ^ 2)).add
      ((hcomp 1).const_mul (2 * a * b))
    have heq := hmin.hasFDerivAt_eq_zero (hder.add ((hcomp 2).const_mul (b ^ 2)))
    simpa [L] using congrArg (fun f : (Fin 6 → ℝ) →L[ℝ] ℝ => f z) heq
  have hL : L = 0 := by
    ext z k
    have h0 := hzero 1 0 z
    have h2 := hzero 0 1 z
    have h1 := hzero 1 1 z
    norm_num at h0 h1 h2
    fin_cases k <;> simp only [_root_.zero_apply]
    · exact h0
    · change L z 1 = 0
      linarith
    · exact h2
  have hstrict := hf.hasStrictFDerivAt one_ne_zero
  change HasStrictFDerivAt (fun v => schur (coordMap v)) L v₀ at hstrict
  rwa [hL] at hstrict

noncomputable def stretch (v : Fin 6 → ℝ) (a b c : ℝ) : Fin 6 → ℝ :=
  ![a * v 0, v 1, b * v 2, a * v 3, c + a * b * v 4, b * v 5]

lemma stretch_base (v : Fin 6 → ℝ) : stretch v 1 1 0 = v := by
  ext k
  fin_cases k <;> simp [stretch]

lemma schur_stretch (v : Fin 6 → ℝ) (a b c : ℝ) :
    schur (stretch v a b c) =
      ![1 - a ^ 2 + a ^ 2 * schur v 0, c + a * b * schur v 1,
        1 - b ^ 2 + b ^ 2 * schur v 2] := by
  ext k
  fin_cases k <;> simp [schur, stretch] <;> ring

lemma square_path_deriv (a : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - (1 + t * a) ^ 2) (-2 * a) 0 := by
  convert ((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1).pow 2).const_sub 1
    using 1 <;> norm_num

lemma schur_onto (v : Fin 6 → ℝ) (hn : v 1 ^ 2 ≠ 1) (hz : schur v = 0)
    (d : Fin 3 → ℝ) (hd : ∀ z : Fin 6 → ℝ, ∑ k, d k * fderiv ℝ schur v z k = 0) :
    d = 0 := by
  have hrelation (a b c : ℝ) : d 0 * (-2 * a) + d 1 * c + d 2 * (-2 * b) = 0 := by
    let p : ℝ → Fin 6 → ℝ := fun t => stretch v (1 + t * a) (1 + t * b) (t * c)
    have hp : DifferentiableAt ℝ p 0 := by
      apply differentiableAt_pi.mpr
      intro k
      fin_cases k <;> norm_num [p, stretch] <;> fun_prop
    have hp0 : v = p 0 := by simpa [p] using (stretch_base v).symm
    have hpath : (fun t => schur (p t)) =
        (fun t => ![1 - (1 + t * a) ^ 2, t * c, 1 - (1 + t * b) ^ 2]) := by
      funext t
      simp [p, schur_stretch, hz]
    have hder : HasDerivAt (fun t => schur (p t)) (![-2 * a, c, -2 * b]) 0 := by
      rw [hpath]
      apply hasDerivAt_pi.mpr
      intro k
      fin_cases k
      · simpa using square_path_deriv a
      · simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
      · simpa using square_path_deriv b
    have hchain := (schur_strict v hn).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp.hasDerivAt hp0
    have heq := hchain.unique hder
    have hh := hd (deriv p 0)
    rw [heq] at hh
    simpa [Fin.sum_univ_succ, add_assoc] using hh
  have h0 := hrelation 1 0 0
  have h1 := hrelation 0 0 1
  have h2 := hrelation 0 1 0
  norm_num at h0 h1 h2
  ext k
  fin_cases k
  · change d 0 = 0
    linarith
  · exact h1
  · change d 2 = 0
    linarith
/-- See the module docstring. -/
theorem schur_facts :
    (∀ v : Fin 6 → ℝ, v 1 ^ 2 ≠ 1 →
      (corrOfVec v).det = (1 - v 1 ^ 2) * (schur v 0 * schur v 2 - schur v 1 ^ 2)) ∧
    (∀ v : Fin 6 → ℝ, v 1 ^ 2 ≠ 1 → HasStrictFDerivAt schur (fderiv ℝ schur v) v) ∧
    (∀ v₀ : Fin 6 → ℝ, v₀ ∈ coordDomain → coordMap v₀ = v₀ → v₀ 1 ^ 2 ≠ 1 → schur v₀ = 0 →
      HasStrictFDerivAt (fun v => schur (coordMap v))
        (0 : (Fin 6 → ℝ) →L[ℝ] (Fin 3 → ℝ)) v₀) ∧
    (∀ v₀ : Fin 6 → ℝ, v₀ 1 ^ 2 ≠ 1 → schur v₀ = 0 →
      ∀ d : Fin 3 → ℝ, (∀ z : Fin 6 → ℝ, ∑ k, d k * fderiv ℝ schur v₀ z k = 0) → d = 0) := by
  exact ⟨schur_det, schur_strict, schur_comp_strict, schur_onto⟩

end FixedPoints.Helpers.N4Schur
