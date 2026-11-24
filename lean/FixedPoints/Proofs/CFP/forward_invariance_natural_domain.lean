import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.forward_invariance_natural_domain

open Matrix

lemma centering_sq (p : ℕ) (hp : 1 ≤ p) : H p * H p = H p := by
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have ho : onesMat p * onesMat p = (p : ℝ) • onesMat p := by
    ext i j
    simp [onesMat, Matrix.mul_apply]
  simp only [H, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ho]
  simp only [inv_mul_cancel₀ hn, mul_one]
  abel

lemma centering_symm (p : ℕ) : (H p)ᵀ = H p := by
  ext i j
  simp [H, onesMat, Matrix.one_apply, eq_comm]

lemma scatter_gram {p : ℕ} (hp : 1 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R.PosSemidef) : (R * H p) * (R * H p)ᵀ = R * H p * R := by
  have hr : Rᵀ = R := by simpa using hR.isHermitian.eq
  rw [transpose_mul, hr, centering_symm]
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc R (H p) (H p), centering_sq p hp]

lemma gram_ones_rows {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    (hX : X * Xᵀ = onesMat p) (i j : Fin p) : X i = X j := by
  have hd : ∀ a b, X a ⬝ᵥ X b = 1 := by
    intro a b
    have hab := congrFun (congrFun hX a) b
    simpa [Matrix.mul_apply, dotProduct, onesMat] using hab
  have hz : (X i - X j) ⬝ᵥ (X i - X j) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hd, hd, hd, hd]
    norm_num
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)

lemma pearson_preserves {p : ℕ} (hp : 2 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : NaturalDomain R) : NaturalDomain (pearson R) := by
  have hp1 : 1 ≤ p := by omega
  have hd := FixedPoints.Goal.every_d_i_is_positive_on p hp1 R hR
  have hdn : ∀ i, rowLen R i ≠ 0 := fun i => ne_of_gt (hd i)
  have hs : Rᵀ = R := by simpa using hR.1.isHermitian.eq
  have hsym : ∀ i j, R j i = R i j := fun i j => congrFun (congrFun hs i) j
  let L : Matrix (Fin p) (Fin p) ℝ := diagonal (fun i => (rowLen R i)⁻¹)
  let X : Matrix (Fin p) (Fin p) ℝ := L * (R * H p)
  have hgram : X * Xᵀ = pearson R := by
    calc
      X * Xᵀ = L * ((R * H p) * (R * H p)ᵀ) * L := by
        simp [X, L, transpose_mul, Matrix.mul_assoc]
      _ = pearson R := by rw [scatter_gram hp1 R hR.1]; rfl
  have hpos : (pearson R).PosSemidef := by
    rw [← hgram]
    simpa using Matrix.posSemidef_self_mul_conjTranspose X
  have hscatter : (R * H p * R).PosSemidef := by
    rw [← scatter_gram hp1 R hR.1]
    simpa using Matrix.posSemidef_self_mul_conjTranspose (R * H p)
  have hsq : ∀ i, rowLen R i ^ 2 = (R * H p * R) i i := by
    intro i
    exact Real.sq_sqrt (hscatter.diag_nonneg)
  refine ⟨hpos, ?_, ?_⟩
  · intro i
    simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [← hsq i]
    field_simp [hdn i]
  · intro heq
    have hrows : ∀ i j, X i = X j := gram_ones_rows X (hgram.trans heq)
    have hx : ∀ i j, rowLen R i * X i j =
        R i j - (p : ℝ)⁻¹ * ∑ k, R i k := by
      intro i j
      dsimp [X, L]
      rw [Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (hdn i), one_mul]
      rw [H, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
      simp [onesMat, Matrix.mul_apply]
    apply hR.2.2
    ext i j
    have hi : rowLen R i * (X i i - X i j) = 1 - R i j := by
      rw [mul_sub, hx, hx, hR.2.1 i]
      ring
    have hj : rowLen R j * (X i i - X i j) = R i j - 1 := by
      rw [hrows i j, mul_sub, hx, hx, hR.2.1 j, hsym i j]
      ring
    have hdij : 0 < rowLen R i + rowLen R j := add_pos (hd i) (hd j)
    have hz : X i i - X i j = 0 := by
      have hmul : (rowLen R i + rowLen R j) * (X i i - X i j) = 0 := by
        nlinarith [hi, hj]
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hdij)
    change R i j = 1
    rw [hz, mul_zero] at hi
    linarith

theorem solution :
    ∀ (p : ℕ), 2 ≤ p →
  (∀ R : Matrix (Fin p) (Fin p) ℝ,
    NaturalDomain R → NaturalDomain (pearson R)) ∧
  (∀ R₀ : Matrix (Fin p) (Fin p) ℝ, NaturalDomain R₀ →
    ∃ R : ℕ → Matrix (Fin p) (Fin p) ℝ,
      R 0 = R₀ ∧
      (∀ n : ℕ, R (n + 1) = pearson (R n)) ∧
      (∀ n : ℕ, NaturalDomain (R n) ∧
        ∀ i : Fin p, 0 < rowLen (R n) i)) := by
  intro p hp
  have hstep := pearson_preserves hp
  refine ⟨hstep, ?_⟩
  intro R₀ hR₀
  refine ⟨fun n => (pearson^[n]) R₀, rfl, ?_, ?_⟩
  · intro n
    exact Function.iterate_succ_apply' pearson n R₀
  · intro n
    have hn : NaturalDomain ((pearson^[n]) R₀) := by
      induction n with
      | zero => exact hR₀
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hstep _ ih
    exact ⟨hn, FixedPoints.Goal.every_d_i_is_positive_on p (by omega) _ hn⟩

end FixedPoints.Proofs.CFP.forward_invariance_natural_domain
