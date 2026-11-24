import FixedPoints.Defs
open FixedPoints.AllEqualLengthQuadraticAtlas
namespace FixedPoints.Proofs.AllEqualLengthQuadraticAtlas.the_degenerate_l_0_case_yields

lemma R_zero (p : ℕ) (hp : 2 ≤ p) :
    EqualLength.R 1 (0 : Matrix (Fin p) (Fin p) ℝ) =
      ((p : ℝ) / ((p : ℝ) - 1)) • H p := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp4 : 4 * (p : ℝ) - 4 ≠ 0 := by linarith
  unfold EqualLength.R EqualLength.α EqualLength.μ EqualLength.qd H
  ext i j
  norm_num [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.vecMulVec, dotProduct, onesMat, ones]
  field_simp [hp0, hp1, hp4]
  <;> ring

lemma matrix_eq_zero_of_rank_zero {p : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.rank = 0) : Q = 0 := by
  apply Matrix.toLin'.injective
  change Q.mulVecLin = (0 : Matrix (Fin p) (Fin p) ℝ).mulVecLin
  rw [Matrix.mulVecLin_zero]
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hQ)

theorem solution :
    ∀ (p r : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) (hrp : r ≤ p - 1)
  (hl : p - r - 1 = 0) (R : Matrix (Fin p) (Fin p) ℝ),
  (∃ Q : Matrix (Fin p) (Fin p) ℝ,
    EqualLength.Admissible (p - r) Q ∧ R = EqualLength.R (p - r) Q) ↔
  R = ((p : ℝ) / ((p : ℝ) - 1)) • H p := by
  intro p r hp hr hrp hl R
  have hk : p - r = 1 := by omega
  rw [hk]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    have hzero : Q = 0 := matrix_eq_zero_of_rank_zero Q (by
      simpa using hQ.2.1)
    rw [hzero]
    exact R_zero p hp
  · intro hR
    refine ⟨0, ?_, ?_⟩
    · simp [EqualLength.Admissible, IsOrthProj]
    · rw [hR, R_zero p hp]

end FixedPoints.Proofs.AllEqualLengthQuadraticAtlas.the_degenerate_l_0_case_yields
