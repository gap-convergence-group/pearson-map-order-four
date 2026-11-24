import FixedPoints.Defs
import FixedPoints.Group
open Matrix
open scoped BigOperators
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.complex_criterion_centered_planar_isotropy

lemma centered_entry {p : ℕ} (X : Matrix (Fin p) (Fin 2) ℝ)
    (a b : Fin 2) :
    (Xᵀ * H p * X) a b =
      (∑ j, X j a * X j b) - (p : ℝ)⁻¹ * (∑ j, X j a) * (∑ j, X j b) := by
  rw [H, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, onesMat, Matrix.of_apply,
    mul_one, ← Finset.mul_sum]
  ring

theorem solution :
    ∀ (p : ℕ) (hp : 2 ≤ p) (θ : Fin p → ℝ)
  (z : Fin p → ℂ) (hz : ∀ j, z j = Complex.exp (Complex.I * (θ j : ℂ)))
  (X : Matrix (Fin p) (Fin 2) ℝ)
  (hX : ∀ j, X j = ![Real.cos (θ j), Real.sin (θ j)])
  (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M = Xᵀ * H p * X)
  (F : ℂ) (hF : F = (∑ j, z j ^ 2) - (1 / (p : ℂ)) * (∑ j, z j) ^ 2),
  F.re = M 0 0 - M 1 1 ∧
  F.im = 2 * M 0 1 ∧
  (F = 0 ↔
    M = ((1 / 2 : ℝ) * ((p : ℝ) - (1 / (p : ℝ)) * ‖∑ j, z j‖ ^ 2)) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  classical
  intro p hp θ z hz X hX M hM F hF
  have hzr (j : Fin p) : (z j).re = X j 0 := by
    simp [hz j, hX j, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hzi (j : Fin p) : (z j).im = X j 1 := by
    simp [hz j, hX j, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  have hentry (a b : Fin 2) : M a b =
      (∑ j, X j a * X j b) - (p : ℝ)⁻¹ * (∑ j, X j a) * (∑ j, X j b) := by
    rw [hM, centered_entry]
  have hcross : (∑ j, X j 1 * X j 0) = ∑ j, X j 0 * X j 1 := by
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hcoeff : (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) := by simp
  have hre : F.re = M 0 0 - M 1 1 := by
    rw [hF, hcoeff, hentry, hentry]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, pow_two,
      Complex.re_sum, Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im,
      hzr, hzi, zero_mul, sub_zero, Finset.sum_sub_distrib, one_div]
    ring
  have him : F.im = 2 * M 0 1 := by
    rw [hF, hcoeff, hentry]
    simp only [Complex.sub_im, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.re_sum, Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im,
      hzr, hzi, zero_mul, add_zero, Finset.sum_add_distrib, one_div]
    rw [hcross]
    ring
  have hsym : M 1 0 = M 0 1 := by
    rw [hentry, hentry, hcross]
    ring
  have hunit (j : Fin p) : X j 0 ^ 2 + X j 1 ^ 2 = 1 := by
    simp [hX j, add_comm]
  have hsumunit : (∑ j, X j 0 ^ 2) + (∑ j, X j 1 ^ 2) = (p : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hnorm : ‖∑ j, z j‖ ^ 2 =
      (∑ j, X j 0) ^ 2 + (∑ j, X j 1) ^ 2 := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.re_sum,
      Complex.im_sum, hzr, hzi, pow_two]
  have htrace : M 0 0 + M 1 1 =
      (p : ℝ) - (1 / (p : ℝ)) * ‖∑ j, z j‖ ^ 2 := by
    rw [hentry, hentry, hnorm]
    simp only [← pow_two, one_div] at *
    nlinarith [hsumunit]
  simp only [one_div] at htrace
  refine ⟨hre, him, ?_⟩
  constructor
  · intro hzero
    have hr : M 0 0 - M 1 1 = 0 := by simpa [hzero] using hre.symm
    have hi : 2 * M 0 1 = 0 := by simpa [hzero] using him.symm
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.smul_apply, Matrix.one_apply] <;> linarith
  · intro hscalar
    apply Complex.ext
    · simpa [hscalar] using hre
    · simpa [hscalar] using him

end FixedPoints.Proofs.CFP.complex_criterion_centered_planar_isotropy
