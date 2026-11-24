import Mathlib

/-!
# Rank in Schur-complement coordinates

For 2×2 real matrices `U`, `V`, `E` with `U` nonsingular, the 4×4 matrix `X Xᵀ + Z E Zᵀ` with
`X = (U; V)` and `Z = (0; I)`, that is, the block matrix with blocks `U Uᵀ`, `U Vᵀ`, `V Uᵀ`,
`V Vᵀ + E`, has rank `2 + rank E`. Stated for the block matrix indexed by `Fin 2 ⊕ Fin 2` and for
its reindexing by `Fin 4`.
-/

open Matrix

namespace FixedPoints.Helpers.N4SchurRank
/-- The linear map of a block-diagonal matrix is the product of the maps of the two blocks, read
through the identification of `m ⊕ n → K` with `(m → K) × (n → K)`. -/
theorem mulVecLin_fromBlocks_diag {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m m K) (D : Matrix n n K) :
    (fromBlocks A 0 0 D).mulVecLin =
      ((LinearEquiv.sumArrowLequivProdArrow m n K K).symm :
          (m → K) × (n → K) →ₗ[K] (m ⊕ n → K)) ∘ₗ
        (A.mulVecLin.prodMap D.mulVecLin) ∘ₗ
        ((LinearEquiv.sumArrowLequivProdArrow m n K K) :
          (m ⊕ n → K) →ₗ[K] (m → K) × (n → K)) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  have h1 : ((LinearEquiv.sumArrowLequivProdArrow m n K K) v).1 = v ∘ Sum.inl := rfl
  have h2 : ((LinearEquiv.sumArrowLequivProdArrow m n K K) v).2 = v ∘ Sum.inr := rfl
  rcases i with i | i
  · simp [fromBlocks_mulVec, h1]
  · simp [fromBlocks_mulVec, h2]

/-- The rank of a block-diagonal matrix is the sum of the ranks of its two blocks. -/
theorem rank_fromBlocks_diag {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m m K) (D : Matrix n n K) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  unfold Matrix.rank
  rw [mulVecLin_fromBlocks_diag, LinearMap.range_comp, LinearEquiv.finrank_map_eq,
    LinearEquiv.range_comp, LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq,
    Module.finrank_prod]

/-- The block matrix factors as `L * D * Lᵀ` with `L = (U 0; V 1)` and `D = (1 0; 0 E)`. -/
theorem factor (U V E : Matrix (Fin 2) (Fin 2) ℝ) :
    fromBlocks U 0 V (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E *
        (fromBlocks U 0 V (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ =
      fromBlocks (U * Uᵀ) (U * Vᵀ) (V * Uᵀ) (V * Vᵀ + E) := by
  simp [fromBlocks_transpose, fromBlocks_multiply]

/-- The factor `L = (U 0; V 1)` is invertible when `U` is. -/
theorem isUnit_det_L (U V : Matrix (Fin 2) (Fin 2) ℝ) (hU : IsUnit U.det) :
    IsUnit (fromBlocks U 0 V (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  rw [det_fromBlocks_zero₁₂, det_one, mul_one]
  exact hU

/-- The first conjunct of `schur_rank`: the rank of the block matrix indexed by `Fin 2 ⊕ Fin 2`. -/
theorem schur_rank_sum (U V E : Matrix (Fin 2) (Fin 2) ℝ) (hU : IsUnit U.det) :
    (fromBlocks (U * Uᵀ) (U * Vᵀ) (V * Uᵀ) (V * Vᵀ + E)).rank = 2 + E.rank := by
  have hL := isUnit_det_L U V hU
  have hLT : IsUnit ((fromBlocks U 0 V (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ).det := by
    rw [det_transpose]
    exact hL
  rw [← factor U V E, rank_mul_eq_left_of_isUnit_det _ _ hLT,
    rank_mul_eq_right_of_isUnit_det _ _ hL, rank_fromBlocks_diag, rank_one, Fintype.card_fin]
/-- See the module docstring. -/
theorem schur_rank (U V E : Matrix (Fin 2) (Fin 2) ℝ) (hU : IsUnit U.det) :
    (Matrix.fromBlocks (U * Uᵀ) (U * Vᵀ) (V * Uᵀ) (V * Vᵀ + E)).rank = 2 + E.rank ∧
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (U * Uᵀ) (U * Vᵀ) (V * Uᵀ) (V * Vᵀ + E))).rank = 2 + E.rank := by
  refine ⟨schur_rank_sum U V E hU, ?_⟩
  rw [rank_reindex]
  exact schur_rank_sum U V E hU

end FixedPoints.Helpers.N4SchurRank
