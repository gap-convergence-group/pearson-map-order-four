import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.CFP.sum_difference_conic_identity
import FixedPoints.Cards.CFP.admissibility_four_point_branch
import FixedPoints.Cards.FPC.centered_isotropy_equal_length_fixed_points
open Matrix
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.uniform_centered_row_length_bounds

theorem solution :
    ∀ (u v : ℝ) (X : Matrix (Fin 4) (Fin 2) ℝ),
  u ∈ Set.Icc (1 / 3 : ℝ) 1 →
  v = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 →
  X = !![u, Real.sqrt (1 - u ^ 2);
         u, -Real.sqrt (1 - u ^ 2);
         -v, Real.sqrt (1 - v ^ 2);
         -v, -Real.sqrt (1 - v ^ 2)] →
  |u - v| ≤ (2 / 3 : ℝ) ∧
  ∀ i : Fin 4,
    (16 / 9 : ℝ) ≤ rowLen (X * Xᵀ) i ^ 2 ∧
    rowLen (X * Xᵀ) i ^ 2 = (u + v) ^ 2 ∧
    (u + v) ^ 2 ≤ 2 := by
  intro u v X hu hv hX
  have hadm := FixedPoints.CFP.admissibility_four_point_branch
    u v (Real.sqrt (1 - u ^ 2)) (Real.sqrt (1 - v ^ 2)) X
    hu hv rfl rfl hX
  have hvI := hadm.1
  have huSq := hadm.2.2.1.2.2
  have hvSq := hadm.2.2.2.1.2.2
  have ht : |u - v| ≤ (2 / 3 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2, hvI.1, hvI.2]
  have hconic := FixedPoints.CFP.sum_difference_conic_identity
    u v (u + v) (u - v) hu hv rfl rfl
  have htSq : (u - v) ^ 2 ≤ (4 / 9 : ℝ) := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 2 / 3 + (u - v) by linarith [h.1])]
  have hsLower : (16 / 9 : ℝ) ≤ (u + v) ^ 2 := by
    nlinarith
  have hsUpper : (u + v) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (u - v)]
  have hrows : ∀ i : Fin 4, ∑ j : Fin 2, X i j ^ 2 = 1 := by
    intro i
    rw [hX]
    fin_cases i <;> simp [Fin.sum_univ_succ] <;> nlinarith
  have hiso : Xᵀ * H 4 * X = (u + v) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hX]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.transpose_apply, Matrix.one_apply] <;>
      nlinarith
  have hlen := (FixedPoints.FPC.centered_isotropy_equal_length_fixed_points
    4 2 (by norm_num) (by norm_num) X (X * Xᵀ) hrows rfl).1
    ((u + v) ^ 2) (by linarith) hiso
  refine ⟨ht, ?_⟩
  intro i
  have hi := hlen.2.2.2.2.2 i
  exact ⟨by simpa only [hi] using hsLower, hi, hsUpper⟩

end FixedPoints.Proofs.CFP.uniform_centered_row_length_bounds
