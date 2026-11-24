import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.rank_bound_singular_fixed_points

lemma centering_mul_onesMat (p : ℕ) (hp : 0 < p) : H p * onesMat p = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hJ : onesMat p * onesMat p = (p : ℝ) • onesMat p := by
    ext i j
    simp [onesMat, Matrix.mul_apply]
  simp [H, sub_mul, hJ, smul_smul, hp0]

lemma centering_sq (p : ℕ) (hp : 0 < p) : H p * H p = H p := by
  calc
    H p * H p = H p * (1 - (p : ℝ)⁻¹ • onesMat p) := rfl
    _ = H p := by
      rw [mul_sub, Matrix.mul_smul, centering_mul_onesMat p hp]
      simp

lemma centering_transpose (p : ℕ) : (H p)ᵀ = H p := by
  have hJ : (onesMat p)ᵀ = onesMat p := rfl
  simp only [H, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hJ]

lemma centering_rank_le (p : ℕ) (hp : 0 < p) : (H p).rank ≤ p - 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hones : H p *ᵥ ones p = 0 := by
    rw [H, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp [ones, onesMat, Matrix.mulVec, dotProduct, hp0]
  have hker : LinearMap.ker (H p).mulVecLin ≠ ⊥ := by
    intro hzero
    have hm : ones p ∈ LinearMap.ker (H p).mulVecLin := hones
    rw [hzero, Submodule.mem_bot] at hm
    have he := congrFun hm ⟨0, hp⟩
    norm_num [ones] at he
  have hdim : Module.finrank ℝ (LinearMap.ker (H p).mulVecLin) ≠ 0 :=
    fun hzero => hker (Submodule.finrank_eq_zero.mp hzero)
  have hsum : (H p).rank + Module.finrank ℝ (LinearMap.ker (H p).mulVecLin) = p := by
    simpa [Matrix.rank] using (H p).mulVecLin.finrank_range_add_finrank_ker
  omega

theorem solution :
    ∀ (p : ℕ) (hp : 2 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ),
  NaturalDomain R →
    (pearson R).rank = (R * H p).rank ∧
    (R * H p).rank ≤ min R.rank (p - 1) ∧
    (pearson R = R → R.det = 0) := by
  classical
  intro p hp R hR
  have hp0 : 0 < p := lt_of_lt_of_le (by decide : 0 < 2) hp
  have hlen : ∀ i, rowLen R i ≠ 0 := fun i =>
    ne_of_gt (FixedPoints.Goal.every_d_i_is_positive_on p (by omega) R hR i)
  let A : Matrix (Fin p) (Fin p) ℝ := diagonal (fun i => (rowLen R i)⁻¹)
  have hA : A.det ≠ 0 := by
    simp only [A, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hlen i)
  have hRsym : Rᵀ = R := hR.1.isHermitian.isSymm.eq
  have hgram : (R * H p) * (R * H p)ᵀ = R * H p * R := by
    rw [Matrix.transpose_mul, centering_transpose, hRsym]
    calc
      (R * H p) * (H p * R) = R * (H p * H p) * R := by
        simp only [Matrix.mul_assoc]
      _ = R * H p * R := by rw [centering_sq p hp0]
  have hrank : (pearson R).rank = (R * H p).rank := by
    change (A * (R * H p * R) * A).rank = (R * H p).rank
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero A _ hA,
      Matrix.rank_mul_eq_right_of_det_ne_zero A _ hA, ← hgram]
    exact Matrix.rank_self_mul_transpose (R * H p)
  have hbound : (R * H p).rank ≤ min R.rank (p - 1) :=
    le_min (Matrix.rank_mul_le_left R (H p))
      ((Matrix.rank_mul_le_right R (H p)).trans (centering_rank_le p hp0))
  refine ⟨hrank, hbound, ?_⟩
  intro hfixed
  by_contra hdet
  have hfull : R.rank = p := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  rw [hfixed, hfull] at hrank
  have hsmall := (le_min_iff.mp hbound).2
  omega

end FixedPoints.Proofs.CFP.rank_bound_singular_fixed_points
