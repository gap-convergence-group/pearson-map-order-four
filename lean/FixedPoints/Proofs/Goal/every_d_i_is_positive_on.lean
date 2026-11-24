import FixedPoints.Defs
open Matrix
open FixedPoints.Goal
namespace FixedPoints.Proofs.Goal.every_d_i_is_positive_on

lemma ones_sq (p : ℕ) : onesMat p * onesMat p = (p : ℝ) • onesMat p := by
  ext i j
  simp [onesMat, Matrix.mul_apply]

lemma h_sq (p : ℕ) (hp : 1 ≤ p) : H p * H p = H p := by
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  simp only [H, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ones_sq]
  simp only [inv_mul_cancel₀ hn, mul_one]
  abel

lemma h_sym (p : ℕ) : (H p)ᵀ = H p := by
  ext i j
  simp [H, onesMat, Matrix.one_apply, eq_comm]

lemma gram_eq {p : ℕ} (hp : 1 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
    (hs : R.PosSemidef) : R * H p * R = (H p * R)ᵀ * (H p * R) := by
  have hr : Rᵀ = R := by simpa using hs.isHermitian.eq
  rw [transpose_mul, hr, h_sym]
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc R (H p) (H p), h_sq p hp]

theorem solution :
    ∀ (p : ℕ) (hp : 1 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
  (hR : NaturalDomain R), ∀ i : Fin p, 0 < rowLen R i := by
  intro p hp R hR i
  rcases hR with ⟨hpsd, hdiag, hne⟩
  have hgram : rowLenSq R i =
      (fun j => (H p * R) j i) ⬝ᵥ (fun j => (H p * R) j i) := by
    rw [rowLenSq, gram_eq hp R hpsd]
    rfl
  have hnonneg : 0 ≤ rowLenSq R i := by
    rw [hgram]
    exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
  apply Real.sqrt_pos.mpr
  by_contra hn
  have hz : rowLenSq R i = 0 := le_antisymm (le_of_not_gt hn) hnonneg
  have hzcol : (fun j => (H p * R) j i) = 0 :=
    dotProduct_self_eq_zero.mp (hgram.symm.trans hz)
  have hc : ∀ j, R j i - (p : ℝ)⁻¹ * (∑ k, R k i) = 0 := by
    intro j
    have hj := congrFun hzcol j
    rw [H, sub_mul, one_mul, Matrix.smul_mul] at hj
    simpa [onesMat, Matrix.mul_apply] using hj
  have hcol : ∀ j, R j i = 1 := by
    intro j
    have hj := hc j
    have hi := hc i
    rw [hdiag i] at hi
    linarith
  have hr : Rᵀ = R := by simpa using hpsd.isHermitian.eq
  have hrow : ∀ j, R i j = 1 := by
    intro j
    rw [← hcol j]
    exact (congrFun (congrFun hr i) j).symm
  apply hne
  ext j k
  have hx : R *ᵥ (Pi.single k 1 - Pi.single i 1) = 0 := by
    apply hpsd.dotProduct_mulVec_zero_iff.mp
    simp [mulVec_sub, sub_dotProduct, dotProduct_sub, Matrix.mulVec_single,
      single_dotProduct, hdiag, hcol, hrow]
  have hj := congrFun hx j
  simpa [mulVec_sub, Matrix.mulVec_single, hcol, onesMat, sub_eq_zero] using hj

end FixedPoints.Proofs.Goal.every_d_i_is_positive_on
