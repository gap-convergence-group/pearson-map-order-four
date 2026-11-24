import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.FPC.exact_permutation_orbit_counts
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
open Matrix
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.six_orthogonal_repeated_point_fixed_points

lemma perm_H {p : ℕ} (π : Equiv.Perm (Fin p)) :
    (H p).submatrix π π = H p := by
  ext i j
  simp [H, onesMat, Matrix.submatrix_apply, Matrix.one_apply, π.injective.eq_iff]

lemma perm_RHR {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) :
    R.submatrix π π * H p * R.submatrix π π = (R * H p * R).submatrix π π := by
  conv_lhs => rw [← perm_H π]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

lemma perm_len {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (i : Fin p) :
    rowLen (R.submatrix π π) i = rowLen R (π i) := by
  unfold rowLen rowLenSq
  rw [perm_RHR]
  rfl

lemma perm_fixed {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R ∈ FixedPointSet p) (π : Equiv.Perm (Fin p)) :
    R.submatrix π π ∈ FixedPointSet p := by
  rcases hR with ⟨⟨hpos, hdiag, hne⟩, heq⟩
  refine ⟨⟨hpos.submatrix π, fun i => hdiag (π i), ?_⟩, ?_⟩
  · intro h
    apply hne
    ext i j
    have hij := congrFun (congrFun h (π.symm i)) (π.symm j)
    simpa [Matrix.submatrix, onesMat] using hij
  · have hd : D (R.submatrix π π) = (D R).submatrix π π := by
      simp only [D, Matrix.submatrix_diagonal_equiv]
      congr 1
      funext i
      exact perm_len R π i
    rw [perm_RHR, hd, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, heq]

lemma q_gram :
    Q = (!![1, 0; -1, 0; 0, 1; 0, 1] : Matrix (Fin 4) (Fin 2) ℝ) *
      (!![1, 0; -1, 0; 0, 1; 0, 1] : Matrix (Fin 4) (Fin 2) ℝ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two]

lemma q_len (i : Fin 4) : rowLen Q i = (![Real.sqrt 2, Real.sqrt 2, 1, 1] : Fin 4 → ℝ) i := by
  fin_cases i <;>
    norm_num [rowLen, rowLenSq, Q, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      Matrix.one_apply]

lemma q_fixed : Q ∈ FixedPointSet 4 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [q_gram]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose
        (!![1, 0; -1, 0; 0, 1; 0, 1] : Matrix (Fin 4) (Fin 2) ℝ)
  · intro i
    fin_cases i <;> norm_num [Q]
  · intro h
    have hh := congrFun (congrFun h 0) 1
    norm_num [Q, onesMat] at hh
  · ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, q_len]
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
        Matrix.one_apply, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma q_rank : Q.rank = 2 := by
  classical
  let X : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; -1, 0; 0, 1; 0, 1]
  have hx : Xᵀ * X = diagonal (fun _ : Fin 2 => (2 : ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.diagonal_apply]
  rw [q_gram, Matrix.rank_self_mul_transpose]
  change X.rank = 2
  rw [← Matrix.rank_transpose_mul_self X, hx, Matrix.rank_diagonal]
  simp

lemma q_geometry {r : ℕ} (X : Matrix (Fin 4) (Fin r) ℝ)
    (π : Equiv.Perm (Fin 4)) (hX : Q.submatrix π π = X * Xᵀ) :
    ∃ (σ : Equiv.Perm (Fin 4)) (a b : Fin r → ℝ),
      a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧
      X (σ 0) = a ∧ X (σ 1) = -a ∧ X (σ 2) = b ∧ X (σ 3) = b := by
  have hg (i j : Fin 4) : X (π.symm i) ⬝ᵥ X (π.symm j) = Q i j := by
    have h := congrFun (congrFun hX (π.symm i)) (π.symm j)
    simpa [Matrix.submatrix, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h.symm
  have hn : X (π.symm 1) = -X (π.symm 0) := by
    apply eq_neg_iff_add_eq_zero.mpr
    apply dotProduct_self_eq_zero.mp
    rw [add_dotProduct, dotProduct_add, dotProduct_add,
      hg 1 1, hg 1 0, hg 0 1, hg 0 0]
    norm_num [Q]
  have hr : X (π.symm 3) = X (π.symm 2) := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hg 3 3, hg 3 2, hg 2 3, hg 2 2]
    norm_num [Q]
  refine ⟨π.symm, X (π.symm 0), X (π.symm 2), ?_, ?_, ?_, rfl, hn, rfl, hr⟩
  · simpa [Q] using hg 0 0
  · simpa [Q] using hg 2 2
  · simpa [Q] using hg 0 2

theorem solution :
    ∀ (_hp : (2 : ℕ) ≤ 4),
  (FPC.Orb FPC.Q).ncard = 6 ∧
  ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), R ∈ FPC.Orb FPC.Q →
    R ∈ FixedPointSet 4 ∧
    (∀ i : Fin 4, 0 < rowLen R i) ∧
    R.rank = 2 ∧
    ∀ (r : ℕ) (X : Matrix (Fin 4) (Fin r) ℝ), R = X * Xᵀ →
      ∃ (π : Equiv.Perm (Fin 4)) (a b : Fin r → ℝ),
        a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧
        X (π 0) = a ∧ X (π 1) = -a ∧ X (π 2) = b ∧ X (π 3) = b := by
  intro _hp
  have hiso : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using
      (FixedPoints.FPC.isolating_intervals_coupled_quartic
        (Polynomial.C 33 * Polynomial.X ^ 4 - Polynomial.C 28 * Polynomial.X ^ 3 +
          Polynomial.C 166 * Polynomial.X ^ 2 - Polynomial.C 28 * Polynomial.X + Polynomial.C 1)
        rfl).2
  refine ⟨(FixedPoints.FPC.exact_permutation_orbit_counts hiso).2.2.1, ?_⟩
  intro R hR
  rcases hR with ⟨π, rfl⟩
  refine ⟨perm_fixed Q q_fixed π, ?_, ?_, ?_⟩
  · intro i
    rw [perm_len, q_len]
    generalize π i = j
    fin_cases j <;> norm_num
  · rw [Matrix.rank_submatrix, q_rank]
  · intro r X hX
    exact q_geometry X π hX

end FixedPoints.Proofs.FPC.six_orthogonal_repeated_point_fixed_points
