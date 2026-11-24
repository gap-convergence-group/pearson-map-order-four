import FixedPoints.GC4Angular
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Helpers.N4.SchurRank

/-! Proof of card `angular_coordinates_psd_rank` (01a2067e-72d3).

Manuscript `global_convergence_n4`, L4007–L4021: write `X = (U; V)` with `U` the first two rows of
`X`; on `angDomain` the block `U` is invertible (`det U = sin θ₂ > 0`). Reindexed by
`Fin 2 ⊕ Fin 2`, `R = X Xᵀ + Z E Zᵀ` is the block matrix with blocks `U Uᵀ`, `U Vᵀ`, `V Uᵀ`,
`V Vᵀ + E`, which factors as `L * diag(1, E) * Lᵀ` with `L = (U 0; V 1)` invertible. Hence
`R ⪰ 0 ⟺ E ⪰ 0`, and `rank R = 2 + rank E` (card `schur_coordinates_rank`, helper
`N4SchurRank.schur_rank_sum`). The chart `angChart σ` relabels `R` by `σ`, which preserves both. -/

open Matrix
open scoped ContDiff

namespace FixedPoints.Proofs.GC4.angular_coordinates_psd_rank

open FixedPoints.GC4

/-- The first two rows of `angX w`. -/
noncomputable def blockU (w : Fin 6 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; Real.cos (w 0), Real.sin (w 0)]

/-- The last two rows of `angX w`. -/
noncomputable def blockV (w : Fin 6 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (1 - w 3) * Real.cos (w 1), Real.sqrt (1 - w 3) * Real.sin (w 1);
     Real.sqrt (1 - w 5) * Real.cos (w 2), Real.sqrt (1 - w 5) * Real.sin (w 2)]

/-- An entry of `angR w`. -/
lemma angR_apply (w : Fin 6 → ℝ) (i j : Fin 4) :
    angR w i j = (∑ k : Fin 2, angX w i k * angX w j k) + (angZ * angE w * angZᵀ) i j := by
  simp only [angR, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- `angR w`, reindexed by `Fin 2 ⊕ Fin 2`, is the block matrix of the Schur-complement chart. -/
lemma angR_reindex (w : Fin 6 → ℝ) :
    (angR w).submatrix (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2)) =
      fromBlocks (blockU w * (blockU w)ᵀ) (blockU w * (blockV w)ᵀ)
        (blockV w * (blockU w)ᵀ) (blockV w * (blockV w)ᵀ + angE w) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, angR_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    simp [angX, angZ, angE, symTwo, eCoord, blockU, blockV]

/-- `angR w` is symmetric. -/
lemma angR_symm (w : Fin 6 → ℝ) (a b : Fin 4) : angR w a b = angR w b a := by
  rw [angR_apply, angR_apply]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply] <;> ring

/-- `angR w` has unit diagonal when `E₁₁ ≤ 1` and `E₂₂ ≤ 1`. -/
lemma angR_diag (w : Fin 6 → ℝ) (h3 : w 3 ≤ 1) (h5 : w 5 ≤ 1) (a : Fin 4) : angR w a a = 1 := by
  have s3 : Real.sqrt (1 - w 3) ^ 2 = 1 - w 3 := Real.sq_sqrt (by linarith)
  have s5 : Real.sqrt (1 - w 5) ^ 2 = 1 - w 5 := Real.sq_sqrt (by linarith)
  have c0 := Real.cos_sq_add_sin_sq (w 0)
  have c1 := Real.cos_sq_add_sin_sq (w 1)
  have c2 := Real.cos_sq_add_sin_sq (w 2)
  rw [angR_apply]
  fin_cases a <;>
    simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply]
  · linear_combination c0
  · linear_combination (Real.cos (w 1) ^ 2 + Real.sin (w 1) ^ 2) * s3 + (1 - w 3) * c1
  · linear_combination (Real.cos (w 2) ^ 2 + Real.sin (w 2) ^ 2) * s5 + (1 - w 5) * c2

/-- The chart relabels a symmetric unit-diagonal matrix by `σ`. -/
lemma corrOfVec_angChart (σ : Equiv.Perm (Fin 4)) (w : Fin 6 → ℝ) (h3 : w 3 ≤ 1)
    (h5 : w 5 ≤ 1) : corrOfVec (angChart σ w) = (angR w).submatrix σ.symm σ.symm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [corrOfVec, angChart, submatrix_apply, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_two, cons_val_three, cons_val, empty_val', cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    first
      | rfl
      | exact (angR_diag w h3 h5 _).symm
      | exact angR_symm w _ _

/-- `det U = sin θ₂`. -/
lemma det_blockU (w : Fin 6 → ℝ) : (blockU w).det = Real.sin (w 0) := by
  simp [blockU, det_fin_two_of]

lemma isUnit_det_blockU (w : Fin 6 → ℝ) (hw : w ∈ angDomain) : IsUnit (blockU w).det := by
  rw [det_blockU]
  exact (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2.1).ne'.isUnit

/-- `fromBlocks 1 0 0 E` is positive semidefinite iff `E` is. -/
lemma posSemidef_fromBlocks_one (E : Matrix (Fin 2) (Fin 2) ℝ) :
    (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E).PosSemidef ↔ E.PosSemidef := by
  let : Invertible (1 : Matrix (Fin 2) (Fin 2) ℝ) := invertibleOne
  have := PosDef.fromBlocks₁₁ (A := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (0 : Matrix (Fin 2) (Fin 2) ℝ) E PosDef.one
  simpa using this

/-- Schur-complement criterion: the chart's block matrix is positive semidefinite iff `E` is. -/
lemma posSemidef_blocks (U V E : Matrix (Fin 2) (Fin 2) ℝ) (hU : IsUnit U.det) :
    (fromBlocks (U * Uᵀ) (U * Vᵀ) (V * Uᵀ) (V * Vᵀ + E)).PosSemidef ↔ E.PosSemidef := by
  have hL : IsUnit (fromBlocks U 0 V (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    (isUnit_iff_isUnit_det _).mpr (FixedPoints.Helpers.N4SchurRank.isUnit_det_L U V hU)
  have h := hL.posSemidef_star_right_conjugate_iff (x := fromBlocks 1 0 0 E)
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    FixedPoints.Helpers.N4SchurRank.factor U V E, posSemidef_fromBlocks_one E] at h
  exact h

/-- `rank E = 0` only for `E = 0`. -/
lemma eq_zero_of_rank_eq_zero (E : Matrix (Fin 2) (Fin 2) ℝ) (h : E.rank = 0) : E = 0 := by
  unfold Matrix.rank at h
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have := congrArg (fun f => f (Pi.single j 1) i) h
  simpa [Matrix.mulVec_single_one] using this

theorem solution :
    ∀ (σ : Equiv.Perm (Fin 4)) (w : Fin 6 → ℝ), w ∈ GC4.angDomain →
  ((GC4.corrOfVec (GC4.angChart σ w)).PosSemidef ↔ (GC4.angE w).PosSemidef) ∧
  (GC4.corrOfVec (GC4.angChart σ w)).rank = 2 + (GC4.angE w).rank ∧
  (((GC4.corrOfVec (GC4.angChart σ w)).PosSemidef ∧
      (GC4.corrOfVec (GC4.angChart σ w)).rank = 2) ↔ GC4.angE w = 0) ∧
  (((GC4.corrOfVec (GC4.angChart σ w)).PosSemidef ∧
      (GC4.corrOfVec (GC4.angChart σ w)).rank = 3) ↔
    ((GC4.angE w).PosSemidef ∧ (GC4.angE w).rank = 1)) := by
  intro σ w hw
  have h3 : w 3 ≤ 1 := hw.2.2.1.le
  have h5 : w 5 ≤ 1 := hw.2.2.2.le
  have hU := isUnit_det_blockU w hw
  have hR := corrOfVec_angChart σ w h3 h5
  have hpsd : (corrOfVec (angChart σ w)).PosSemidef ↔ (angE w).PosSemidef := by
    rw [hR, posSemidef_submatrix_equiv,
      ← posSemidef_submatrix_equiv (M := angR w) (finSumFinEquiv (m := 2) (n := 2)),
      angR_reindex]
    exact posSemidef_blocks _ _ _ hU
  have hrank : (corrOfVec (angChart σ w)).rank = 2 + (angE w).rank := by
    rw [hR, rank_submatrix, ← rank_submatrix (angR w) (finSumFinEquiv (m := 2) (n := 2))
      (finSumFinEquiv (m := 2) (n := 2)),
      angR_reindex]
    exact FixedPoints.Helpers.N4SchurRank.schur_rank_sum _ _ _ hU
  refine ⟨hpsd, hrank, ?_, ?_⟩
  · rw [hpsd, hrank]
    constructor
    · rintro ⟨-, h⟩
      exact eq_zero_of_rank_eq_zero _ (by omega)
    · intro h
      rw [h]
      exact ⟨PosSemidef.zero, by rw [rank_zero]⟩
  · rw [hpsd, hrank]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, by omega⟩

end FixedPoints.Proofs.GC4.angular_coordinates_psd_rank
