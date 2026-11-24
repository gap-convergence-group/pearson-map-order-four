import FixedPoints.Defs
import FixedPoints.Group
open Matrix
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.zero_exact_residuals_rational_representatives

set_option maxHeartbeats 4000000

lemma pearson_entry (R : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4)
    (hi : 0 ≤ rowLenSq R i) :
    pearson R i j = (R * H 4 * R) i j /
      Real.sqrt (rowLenSq R i * rowLenSq R j) := by
  simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul, rowLen]
  rw [Real.sqrt_mul hi, div_eq_mul_inv, mul_inv]
  ring

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ),
  R ∈ ({vecMulVec (![1, 1, 1, -1] : Fin 4 → ℝ) ![1, 1, 1, -1],
    vecMulVec (![1, 1, -1, -1] : Fin 4 → ℝ) ![1, 1, -1, -1],
    !![1, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1],
    (4 / 3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 / 3 : ℝ) • onesMat 4,
    !![1, -1 / 2, -1 / 2, 0; -1 / 2, 1, -1 / 2, 0;
      -1 / 2, -1 / 2, 1, 0; 0, 0, 0, 1],
    !![1, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1 / 3; 0, 0, 1 / 3, 1]}
    : Set (Matrix (Fin 4) (Fin 4) ℝ)) →
  (∀ i : Fin 4, ∃ j k : Fin 4, R i j ≠ R i k) →
  pearson R - R = 0 := by
  intro R hR _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply sub_eq_zero.mpr <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    rw [pearson_entry] <;>
    norm_num [rowLenSq, H, onesMat, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.vecMulVec, Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]

end FixedPoints.Proofs.FPC.zero_exact_residuals_rational_representatives
