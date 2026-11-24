import Mathlib
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Helpers.N4.SchurRank

/-!
# Angular coordinates near a rank-two correlation matrix

Manuscript `global_convergence_n4`, L3979–L4013. For a symmetric unit-diagonal `4 × 4` matrix `M`
with `M₀₁² < 1` put `c = M₀₁`, `U = (1 0; c √(1 - c²))`, `V = M_{34,12} U^{-T}` (the rows of `V`
are `(M_{k0}, (M_{k1} - c M_{k0}) / √(1 - c²))`) and `S = M_{34,34} - V Vᵀ`. Reindexed by
`Fin 2 ⊕ Fin 2`, `M` is the block matrix with blocks `U Uᵀ`, `U Vᵀ`, `V Uᵀ`, `V Vᵀ + S`
(`decomp`). This is the matrix `R = X Xᵀ + Z E Zᵀ` of the angular parameters exactly when
`θ₂ = arccos c`, the rows of `V` are `√(1 - E_kk) (cos θ_k, sin θ_k)` and `E = S`.

The explicit inverse `ginv φ₁ φ₂` of the chart reads these off: `θ₂ = arccos M₀₁`, the angle of
each row of `V` measured from a reference angle `φ_k` (an `arctan` branch centred at `φ_k`), and the
three entries of `S`. `ginv_angR` is the left inverse, `angR_ginv` the right inverse.

Part (A) (`exists_chart_point`): a positive semidefinite unit-diagonal matrix of rank two has some
`M₀ⱼ² ≠ 1`; after swapping `1` and `j` the Schur complement `S` vanishes since the rank is
`2 + rank S`, so the rows of `V` are unit vectors, and their angles give `w₀` with `E = 0`.

Part (B) (`exists_local_chart`): with source the points of `angDomain` within `π / 2` of `w₀` in
the two angles `θ₃`, `θ₄` and target the matrices with `M₀₁² < 1` whose rows of `V` make an acute
angle with the reference directions, `angChart σ` and `ginv` (composed with the relabelling by `σ`)
are inverse analytic maps.
-/

open Matrix Real
open scoped ContDiff

namespace FixedPoints.Helpers.N4Angular

open FixedPoints.GC4

/-! ### The angular matrix in blocks (copied from the proof of card 72d3) -/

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

/-! ### The block decomposition of a symmetric unit-diagonal matrix -/

/-- A symmetric matrix with unit diagonal. -/
def UnitSymm (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ i, M i i = 1) ∧ ∀ i j, M i j = M j i

/-- `√(1 - c²)`. -/
noncomputable def sq1 (c : ℝ) : ℝ := Real.sqrt (1 - c ^ 2)

lemma sq1_pos {c : ℝ} (hc : c ^ 2 < 1) : 0 < sq1 c := Real.sqrt_pos.mpr (by linarith)

lemma sq1_sq {c : ℝ} (hc : c ^ 2 < 1) : sq1 c ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)

/-- `U = (1 0; c √(1 - c²))`. -/
noncomputable def Uc (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; c, sq1 c]

/-- `V = M_{34,12} U^{-T}` with `U = Uc M₀₁`. -/
noncomputable def Vm (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 2 0, (M 2 1 - M 0 1 * M 2 0) / sq1 (M 0 1);
     M 3 0, (M 3 1 - M 0 1 * M 3 0) / sq1 (M 0 1)]

/-- `S = M_{34,34} - V Vᵀ`. -/
noncomputable def Sm (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 2 2, M 2 3; M 3 2, M 3 3] - Vm M * (Vm M)ᵀ

/-- Reindexed by `Fin 2 ⊕ Fin 2`, a symmetric unit-diagonal `M` with `M₀₁² < 1` is the block
matrix `(U Uᵀ, U Vᵀ; V Uᵀ, V Vᵀ + S)`. -/
lemma decomp (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : UnitSymm M) (hc : M 0 1 ^ 2 < 1) :
    M.submatrix (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2)) =
      fromBlocks (Uc (M 0 1) * (Uc (M 0 1))ᵀ) (Uc (M 0 1) * (Vm M)ᵀ)
        (Vm M * (Uc (M 0 1))ᵀ) (Vm M * (Vm M)ᵀ + Sm M) := by
  have hs := (sq1_pos hc).ne'
  have hs2 := sq1_sq hc
  obtain ⟨hd, hsy⟩ := hM
  rw [show Vm M * (Vm M)ᵀ + Sm M = !![M 2 2, M 2 3; M 3 2, M 3 3] by simp [Sm]]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    simp [Uc, Vm, hd] <;>
    first
      | exact hsy _ _
      | linear_combination (-1 : ℝ) * hs2
      | (field_simp; linarith [hsy 1 2, hsy 1 3])

/-! ### The angle of a vector, measured from a reference direction -/

/-- The angle of `(a, b)` on the branch `(φ - π / 2, φ + π / 2)`: `φ + arctan (q / p)` with
`(p, q)` the vector `(a, b)` rotated by `-φ`. -/
noncomputable def angleOf (φ a b : ℝ) : ℝ :=
  φ + Real.arctan ((-a * Real.sin φ + b * Real.cos φ) / (a * Real.cos φ + b * Real.sin φ))

/-- `angleOf` recovers the angle of a vector of positive length on its branch. -/
lemma angleOf_polar (φ r θ : ℝ) (hr : 0 < r) (h1 : -(π / 2) < θ - φ) (h2 : θ - φ < π / 2) :
    angleOf φ (r * Real.cos θ) (r * Real.sin θ) = θ := by
  have e1 : r * Real.cos θ * Real.cos φ + r * Real.sin θ * Real.sin φ = r * Real.cos (θ - φ) := by
    rw [Real.cos_sub]; ring
  have e2 : -(r * Real.cos θ) * Real.sin φ + r * Real.sin θ * Real.cos φ =
      r * Real.sin (θ - φ) := by
    rw [Real.sin_sub]; ring
  unfold angleOf
  rw [e1, e2, mul_div_mul_left _ _ hr.ne', ← Real.tan_eq_sin_div_cos, Real.arctan_tan h1 h2]
  ring

/-- For `p > 0`, `(p, q) = √(p² + q²) (cos (arctan (q / p)), sin (arctan (q / p)))`. -/
lemma polar_arctan (p q : ℝ) (hp : 0 < p) :
    Real.sqrt (p ^ 2 + q ^ 2) * Real.cos (Real.arctan (q / p)) = p ∧
      Real.sqrt (p ^ 2 + q ^ 2) * Real.sin (Real.arctan (q / p)) = q := by
  have hs : 0 < Real.sqrt (1 + (q / p) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.sqrt (p ^ 2 + q ^ 2) = p * Real.sqrt (1 + (q / p) ^ 2) := by
    rw [show p ^ 2 + q ^ 2 = p ^ 2 * (1 + (q / p) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
  rw [h1, Real.cos_arctan, Real.sin_arctan]
  constructor
  · field_simp
  · field_simp

/-- The vector `(a, b)` is `√(a² + b²)` times the unit vector at angle `angleOf φ a b`, when it
makes an acute angle with the direction `φ`. -/
lemma polar_angleOf (φ a b : ℝ) (hp : 0 < a * Real.cos φ + b * Real.sin φ) :
    Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (angleOf φ a b) = a ∧
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (angleOf φ a b) = b := by
  have hpq : a ^ 2 + b ^ 2 = (a * Real.cos φ + b * Real.sin φ) ^ 2 +
      (-a * Real.sin φ + b * Real.cos φ) ^ 2 := by
    linear_combination (-(a ^ 2 + b ^ 2)) * Real.cos_sq_add_sin_sq φ
  obtain ⟨hcos, hsin⟩ := polar_arctan _ (-a * Real.sin φ + b * Real.cos φ) hp
  rw [← hpq] at hcos hsin
  unfold angleOf
  rw [Real.cos_add, Real.sin_add]
  constructor
  · linear_combination Real.cos φ * hcos - Real.sin φ * hsin + a * Real.cos_sq_add_sin_sq φ
  · linear_combination Real.sin φ * hcos + Real.cos φ * hsin + b * Real.cos_sq_add_sin_sq φ

/-! ### The inverse of the chart -/

/-- The angular parameters read off a symmetric unit-diagonal matrix `M`, with reference angles
`φ₁`, `φ₂` for `θ₃`, `θ₄`: `θ₂ = arccos M₀₁`, the angles of the rows of `V`, and `E = S`. -/
noncomputable def ginv (φ₁ φ₂ : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  ![Real.arccos (M 0 1), angleOf φ₁ (Vm M 0 0) (Vm M 0 1), angleOf φ₂ (Vm M 1 0) (Vm M 1 1),
    Sm M 0 0, Sm M 0 1, Sm M 1 1]

lemma Sm_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 2) :
    Sm M i j =
      !![M 2 2, M 2 3; M 3 2, M 3 3] i j - (Vm M i 0 * Vm M j 0 + Vm M i 1 * Vm M j 1) := by
  simp [Sm, Matrix.mul_apply, Fin.sum_univ_two]

lemma toBlocks₂₂_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (M.submatrix (finSumFinEquiv (m := 2) (n := 2))
      (finSumFinEquiv (m := 2) (n := 2))).toBlocks₂₂ = !![M 2 2, M 2 3; M 3 2, M 3 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma angR_entries (w : Fin 6 → ℝ) :
    angR w 0 1 = Real.cos (w 0) ∧ angR w 2 0 = blockV w 0 0 ∧ angR w 3 0 = blockV w 1 0 ∧
      angR w 2 1 = blockV w 0 0 * Real.cos (w 0) + blockV w 0 1 * Real.sin (w 0) ∧
      angR w 3 1 = blockV w 1 0 * Real.cos (w 0) + blockV w 1 1 * Real.sin (w 0) := by
  simp only [angR_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply, blockV]

lemma sq1_cos {x : ℝ} (h0 : 0 < x) (h1 : x < π) : sq1 (Real.cos x) = Real.sin x :=
  (Real.sin_eq_sqrt_one_sub_cos_sq h0.le h1.le).symm

/-- On `angDomain`, `V` read off `angR w` is the block `blockV w`. -/
lemma Vm_angR (w : Fin 6 → ℝ) (hw : w ∈ angDomain) : Vm (angR w) = blockV w := by
  obtain ⟨e01, e20, e30, e21, e31⟩ := angR_entries w
  have hs := Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Vm, e01, e20, e30, e21, e31, sq1_cos hw.1 hw.2.1, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.isValue] <;>
    field_simp <;> ring

/-- On `angDomain`, `S` read off `angR w` is `E`. -/
lemma Sm_angR (w : Fin 6 → ℝ) (hw : w ∈ angDomain) : Sm (angR w) = angE w := by
  have h := congrArg Matrix.toBlocks₂₂ (angR_reindex w)
  rw [toBlocks₂₂_eq, toBlocks_fromBlocks₂₂] at h
  rw [Sm, h, Vm_angR w hw, add_sub_cancel_left]

/-- Left inverse: `ginv` recovers `w` from `angR w`. -/
lemma ginv_angR (φ₁ φ₂ : ℝ) (w : Fin 6 → ℝ) (hw : w ∈ angDomain)
    (h1 : -(π / 2) < w 1 - φ₁) (h1' : w 1 - φ₁ < π / 2)
    (h2 : -(π / 2) < w 2 - φ₂) (h2' : w 2 - φ₂ < π / 2) :
    ginv φ₁ φ₂ (angR w) = w := by
  have r3 : 0 < Real.sqrt (1 - w 3) := Real.sqrt_pos.mpr (by linarith [hw.2.2.1])
  have r5 : 0 < Real.sqrt (1 - w 5) := Real.sqrt_pos.mpr (by linarith [hw.2.2.2])
  rw [ginv, Vm_angR w hw, Sm_angR w hw, (angR_entries w).1]
  ext i
  fin_cases i
  · exact Real.arccos_cos hw.1.le hw.2.1.le
  · exact angleOf_polar φ₁ _ _ r3 h1 h1'
  · exact angleOf_polar φ₂ _ _ r5 h2 h2'
  all_goals simp [angE, symTwo, eCoord]

/-- Right inverse: `angR (ginv φ₁ φ₂ M) = M` when the rows of `V` make acute angles with the
reference directions. -/
lemma angR_ginv (φ₁ φ₂ : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : UnitSymm M)
    (hc : M 0 1 ^ 2 < 1)
    (hp1 : 0 < Vm M 0 0 * Real.cos φ₁ + Vm M 0 1 * Real.sin φ₁)
    (hp2 : 0 < Vm M 1 0 * Real.cos φ₂ + Vm M 1 1 * Real.sin φ₂) :
    angR (ginv φ₁ φ₂ M) = M := by
  have hc1 : -1 ≤ M 0 1 := by nlinarith
  have hc2 : M 0 1 ≤ 1 := by nlinarith
  have hU : blockU (ginv φ₁ φ₂ M) = Uc (M 0 1) := by
    simp [blockU, Uc, ginv, Real.cos_arccos hc1 hc2, Real.sin_arccos, sq1]
  have hS0 : 1 - Sm M 0 0 = Vm M 0 0 ^ 2 + Vm M 0 1 ^ 2 := by
    rw [Sm_apply]; simp [hM.1 2]; ring
  have hS1 : 1 - Sm M 1 1 = Vm M 1 0 ^ 2 + Vm M 1 1 ^ 2 := by
    rw [Sm_apply]; simp [hM.1 3]; ring
  have hV : blockV (ginv φ₁ φ₂ M) = Vm M := by
    obtain ⟨a1, b1⟩ := polar_angleOf φ₁ _ _ hp1
    obtain ⟨a2, b2⟩ := polar_angleOf φ₂ _ _ hp2
    have g1 : ginv φ₁ φ₂ M 1 = angleOf φ₁ (Vm M 0 0) (Vm M 0 1) := rfl
    have g2 : ginv φ₁ φ₂ M 2 = angleOf φ₂ (Vm M 1 0) (Vm M 1 1) := rfl
    have g3 : ginv φ₁ φ₂ M 3 = Sm M 0 0 := rfl
    have g5 : ginv φ₁ φ₂ M 5 = Sm M 1 1 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [blockV, g1, g2, g3, g5, hS0, hS1, of_apply, cons_val', cons_val_zero,
        cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      assumption
  have hE : angE (ginv φ₁ φ₂ M) = Sm M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [angE, symTwo, eCoord, ginv]
    rw [Sm_apply, Sm_apply, hM.2 3 2]
    simp
    ring
  have h := angR_reindex (ginv φ₁ φ₂ M)
  rw [hU, hV, hE, ← decomp M hM hc] at h
  have h' := congrArg (fun N => N.submatrix (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm) h
  simpa [Matrix.submatrix_submatrix] using h'

/-! ### Smoothness (`C^ω`, hence analyticity) of the chart and of its inverse -/

/-- The correlation matrix of `v`, relabelled by `σ`. -/
noncomputable def Mv (σ : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (corrOfVec v).submatrix σ σ

lemma contDiff_corrOfVec_entry (i j : Fin 4) :
    ContDiff ℝ ω (fun v : Fin 6 → ℝ => corrOfVec v i j) := by
  fin_cases i <;> fin_cases j <;> simp [corrOfVec] <;>
    first | exact contDiff_const | exact contDiff_apply ℝ ℝ _ | fun_prop

lemma contDiff_Mv (σ : Equiv.Perm (Fin 4)) (a b : Fin 4) :
    ContDiff ℝ ω (fun v => Mv σ v a b) :=
  contDiff_corrOfVec_entry (σ a) (σ b)

lemma contDiffAt_sq1 {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ} (hf : ContDiffAt ℝ ω f x)
    (h : f x ^ 2 < 1) : ContDiffAt ℝ ω (fun y => sq1 (f y)) x := by
  unfold sq1
  exact (contDiffAt_const.sub (hf.pow 2)).sqrt (by linarith)

lemma contDiffAt_Vm (σ : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ) (hc : Mv σ v 0 1 ^ 2 < 1)
    (i j : Fin 2) : ContDiffAt ℝ ω (fun v => Vm (Mv σ v) i j) v := by
  have hm := fun a b => (contDiff_Mv σ a b).contDiffAt (x := v)
  have hs := contDiffAt_sq1 (hm 0 1) hc
  have hne : sq1 (Mv σ v 0 1) ≠ 0 := (sq1_pos hc).ne'
  fin_cases i <;> fin_cases j <;>
    simp only [Vm, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · exact hm 2 0
  · exact ((hm 2 1).sub ((hm 0 1).mul (hm 2 0))).fun_div hs hne
  · exact hm 3 0
  · exact ((hm 3 1).sub ((hm 0 1).mul (hm 3 0))).fun_div hs hne

lemma contDiffAt_angleOf (φ : ℝ) {f g : (Fin 6 → ℝ) → ℝ} {v : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ ω f v) (hg : ContDiffAt ℝ ω g v)
    (hp : f v * Real.cos φ + g v * Real.sin φ ≠ 0) :
    ContDiffAt ℝ ω (fun y => angleOf φ (f y) (g y)) v := by
  unfold angleOf
  have h : ContDiffAt ℝ ω (fun y => (-f y * Real.sin φ + g y * Real.cos φ) /
      (f y * Real.cos φ + g y * Real.sin φ)) v :=
    ((hf.neg.mul contDiffAt_const).add (hg.mul contDiffAt_const)).fun_div
      ((hf.mul contDiffAt_const).add (hg.mul contDiffAt_const)) hp
  have h' := (Real.contDiff_arctan (n := ω)).contDiffAt.comp v h
  exact contDiffAt_const.add h'

lemma contDiffAt_Sm (σ : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ) (hc : Mv σ v 0 1 ^ 2 < 1)
    (i j : Fin 2) : ContDiffAt ℝ ω (fun v => Sm (Mv σ v) i j) v := by
  simp only [Sm_apply]
  have hV := contDiffAt_Vm σ v hc
  refine ContDiffAt.sub ?_ (((hV i 0).mul (hV j 0)).add ((hV i 1).mul (hV j 1)))
  fin_cases i <;> fin_cases j <;>
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    exact (contDiff_Mv σ _ _).contDiffAt

/-- The inverse of `angChart σ`, with reference angles `φ₁`, `φ₂`. -/
noncomputable def G (σ : Equiv.Perm (Fin 4)) (φ₁ φ₂ : ℝ) (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ginv φ₁ φ₂ (Mv σ v)

/-- Where `G σ φ₁ φ₂` inverts the chart. -/
def tgt (σ : Equiv.Perm (Fin 4)) (φ₁ φ₂ : ℝ) : Set (Fin 6 → ℝ) :=
  {v | Mv σ v 0 1 ^ 2 < 1 ∧
    0 < Vm (Mv σ v) 0 0 * Real.cos φ₁ + Vm (Mv σ v) 0 1 * Real.sin φ₁ ∧
    0 < Vm (Mv σ v) 1 0 * Real.cos φ₂ + Vm (Mv σ v) 1 1 * Real.sin φ₂}

lemma contDiffAt_G (σ : Equiv.Perm (Fin 4)) (φ₁ φ₂ : ℝ) (v : Fin 6 → ℝ)
    (hv : v ∈ tgt σ φ₁ φ₂) : ContDiffAt ℝ ω (G σ φ₁ φ₂) v := by
  obtain ⟨hc, hp1, hp2⟩ := hv
  have hc1 : Mv σ v 0 1 ≠ -1 := by intro h; rw [h] at hc; norm_num at hc
  have hc2 : Mv σ v 0 1 ≠ 1 := by intro h; rw [h] at hc; norm_num at hc
  have hV := contDiffAt_Vm σ v hc
  have hS := contDiffAt_Sm σ v hc
  refine contDiffAt_pi' fun i => ?_
  fin_cases i
  · show ContDiffAt ℝ ω (fun v => Real.arccos (Mv σ v 0 1)) v
    have h := (contDiffAt_arccos hc1 hc2 (n := ω)).comp v (contDiff_Mv σ 0 1).contDiffAt
    exact h
  · show ContDiffAt ℝ ω (fun v => angleOf φ₁ (Vm (Mv σ v) 0 0) (Vm (Mv σ v) 0 1)) v
    exact contDiffAt_angleOf φ₁ (hV 0 0) (hV 0 1) hp1.ne'
  · show ContDiffAt ℝ ω (fun v => angleOf φ₂ (Vm (Mv σ v) 1 0) (Vm (Mv σ v) 1 1)) v
    exact contDiffAt_angleOf φ₂ (hV 1 0) (hV 1 1) hp2.ne'
  · show ContDiffAt ℝ ω (fun v => Sm (Mv σ v) 0 0) v
    exact hS 0 0
  · show ContDiffAt ℝ ω (fun v => Sm (Mv σ v) 0 1) v
    exact hS 0 1
  · show ContDiffAt ℝ ω (fun v => Sm (Mv σ v) 1 1) v
    exact hS 1 1

lemma contDiffAt_angX (w : Fin 6 → ℝ) (h3 : w 3 < 1) (h5 : w 5 < 1) (a : Fin 4) (k : Fin 2) :
    ContDiffAt ℝ ω (fun w => angX w a k) w := by
  have hq3 : ContDiffAt ℝ ω (fun w : Fin 6 → ℝ => Real.sqrt (1 - w 3)) w :=
    (contDiffAt_const.sub (contDiffAt_apply ℝ ℝ 3 w)).sqrt (by linarith)
  have hq5 : ContDiffAt ℝ ω (fun w : Fin 6 → ℝ => Real.sqrt (1 - w 5)) w :=
    (contDiffAt_const.sub (contDiffAt_apply ℝ ℝ 5 w)).sqrt (by linarith)
  have hcos : ∀ i : Fin 6, ContDiffAt ℝ ω (fun w : Fin 6 → ℝ => Real.cos (w i)) w :=
    fun i => Real.contDiff_cos.contDiffAt.comp w (contDiffAt_apply ℝ ℝ i w)
  have hsin : ∀ i : Fin 6, ContDiffAt ℝ ω (fun w : Fin 6 → ℝ => Real.sin (w i)) w :=
    fun i => Real.contDiff_sin.contDiffAt.comp w (contDiffAt_apply ℝ ℝ i w)
  fin_cases a <;> fin_cases k <;>
    simp only [angX, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two,
      cons_val_three, cons_val, empty_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk]
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact hcos 0
  · exact hsin 0
  · exact hq3.mul (hcos 1)
  · exact hq3.mul (hsin 1)
  · exact hq5.mul (hcos 2)
  · exact hq5.mul (hsin 2)

lemma contDiff_ZEZ (a b : Fin 4) :
    ContDiff ℝ ω (fun w => (angZ * angE w * angZᵀ) a b) := by
  fin_cases a <;> fin_cases b <;>
    simp [angZ, angE, symTwo, eCoord, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | exact contDiff_const | exact contDiff_apply ℝ ℝ _ | fun_prop

lemma contDiffAt_angR (w : Fin 6 → ℝ) (h3 : w 3 < 1) (h5 : w 5 < 1) (a b : Fin 4) :
    ContDiffAt ℝ ω (fun w => angR w a b) w := by
  have hX := contDiffAt_angX w h3 h5
  simp only [angR_apply, Fin.sum_univ_two]
  exact (((hX a 0).mul (hX b 0)).add ((hX a 1).mul (hX b 1))).add (contDiff_ZEZ a b).contDiffAt

lemma contDiffAt_angChart (σ : Equiv.Perm (Fin 4)) (w : Fin 6 → ℝ) (h3 : w 3 < 1)
    (h5 : w 5 < 1) : ContDiffAt ℝ ω (angChart σ) w := by
  refine contDiffAt_pi' fun i => ?_
  fin_cases i <;> exact contDiffAt_angR w h3 h5 _ _

/-! ### Part (B): the local chart -/

lemma unitSymm_Mv (σ : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ) : UnitSymm (Mv σ v) := by
  constructor
  · intro i
    simp only [Mv, submatrix_apply]
    generalize σ i = k
    fin_cases k <;> rfl
  · intro i j
    simp only [Mv, submatrix_apply]
    generalize σ i = a
    generalize σ j = b
    fin_cases a <;> fin_cases b <;> rfl

lemma corrOfVec_injective : Function.Injective corrOfVec := by
  intro u v h
  have e := fun i j => congrFun (congrFun h i) j
  ext k
  fin_cases k
  · exact e 0 1
  · exact e 0 2
  · exact e 0 3
  · exact e 1 2
  · exact e 1 3
  · exact e 2 3

lemma Mv_angChart (σ : Equiv.Perm (Fin 4)) (w : Fin 6 → ℝ) (h3 : w 3 ≤ 1) (h5 : w 5 ≤ 1) :
    Mv σ (angChart σ w) = angR w := by
  rw [Mv, corrOfVec_angChart σ w h3 h5, submatrix_submatrix]
  simp

lemma Sm_diag_le (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : UnitSymm M) (i : Fin 2) : Sm M i i ≤ 1 := by
  rw [Sm_apply]
  fin_cases i <;> simp [hM.1 2, hM.1 3] <;> nlinarith [sq_nonneg (Vm M 0 0), sq_nonneg (Vm M 0 1),
    sq_nonneg (Vm M 1 0), sq_nonneg (Vm M 1 1)]

/-- Right inverse on the target. -/
lemma angChart_G (σ : Equiv.Perm (Fin 4)) (φ₁ φ₂ : ℝ) (v : Fin 6 → ℝ)
    (hv : v ∈ tgt σ φ₁ φ₂) : angChart σ (G σ φ₁ φ₂ v) = v := by
  obtain ⟨hc, hp1, hp2⟩ := hv
  have hA := angR_ginv φ₁ φ₂ (Mv σ v) (unitSymm_Mv σ v) hc hp1 hp2
  have h3 : G σ φ₁ φ₂ v 3 ≤ 1 := Sm_diag_le _ (unitSymm_Mv σ v) 0
  have h5 : G σ φ₁ φ₂ v 5 ≤ 1 := Sm_diag_le _ (unitSymm_Mv σ v) 1
  apply corrOfVec_injective
  rw [corrOfVec_angChart σ _ h3 h5]
  unfold G
  rw [hA, Mv, submatrix_submatrix]
  simp

/-- Where `angChart σ` is inverted by `G σ φ₁ φ₂`. -/
def src (φ₁ φ₂ : ℝ) : Set (Fin 6 → ℝ) :=
  angDomain ∩ {w | -(π / 2) < w 1 - φ₁ ∧ w 1 - φ₁ < π / 2 ∧
    -(π / 2) < w 2 - φ₂ ∧ w 2 - φ₂ < π / 2}

/-- Left inverse on the source. -/
lemma G_angChart (σ : Equiv.Perm (Fin 4)) (φ₁ φ₂ : ℝ) (w : Fin 6 → ℝ) (hw : w ∈ src φ₁ φ₂) :
    G σ φ₁ φ₂ (angChart σ w) = w := by
  obtain ⟨hd, h1, h1', h2, h2'⟩ := hw
  unfold G
  rw [Mv_angChart σ w hd.2.2.1.le hd.2.2.2.le]
  exact ginv_angR φ₁ φ₂ w hd h1 h1' h2 h2'

lemma isOpen_src (φ₁ φ₂ : ℝ) : IsOpen (src φ₁ φ₂) := by
  refine IsOpen.inter ?_ ?_
  · refine (isOpen_lt (by fun_prop) (by fun_prop)).and ((isOpen_lt (by fun_prop)
      (by fun_prop)).and ((isOpen_lt (by fun_prop) (by fun_prop)).and
        (isOpen_lt (by fun_prop) (by fun_prop))))
  · refine (isOpen_lt (by fun_prop) (by fun_prop)).and ((isOpen_lt (by fun_prop)
      (by fun_prop)).and ((isOpen_lt (by fun_prop) (by fun_prop)).and
        (isOpen_lt (by fun_prop) (by fun_prop))))

lemma isOpen_tgt (σ : Equiv.Perm (Fin 4)) (φ₁ φ₂ : ℝ) : IsOpen (tgt σ φ₁ φ₂) := by
  set s : Set (Fin 6 → ℝ) := {v | Mv σ v 0 1 ^ 2 < 1} with hs_def
  have hs : IsOpen s :=
    isOpen_lt (((contDiff_Mv σ 0 1).continuous).pow 2) continuous_const
  have hcont : ∀ (k : Fin 2) (φ : ℝ), ContinuousOn
      (fun v => Vm (Mv σ v) k 0 * Real.cos φ + Vm (Mv σ v) k 1 * Real.sin φ) s := by
    intro k φ v hv
    exact ((((contDiffAt_Vm σ v hv k 0).mul contDiffAt_const).add
      ((contDiffAt_Vm σ v hv k 1).mul contDiffAt_const)).continuousAt).continuousWithinAt
  have h1 := (hcont 0 φ₁).isOpen_inter_preimage hs (isOpen_Ioi (a := (0 : ℝ)))
  have h2 := ((hcont 1 φ₂).mono Set.inter_subset_left).isOpen_inter_preimage h1
    (isOpen_Ioi (a := (0 : ℝ)))
  convert h2 using 1
  ext v
  simp [tgt, hs_def, and_assoc]

lemma continuousOn_angChart (σ : Equiv.Perm (Fin 4)) (φ₁ φ₂ : ℝ) :
    ContinuousOn (angChart σ) (src φ₁ φ₂) := fun w hw =>
  (contDiffAt_angChart σ w hw.1.2.2.1 hw.1.2.2.2).continuousAt.continuousWithinAt

lemma continuousOn_G (σ : Equiv.Perm (Fin 4)) (φ₁ φ₂ : ℝ) :
    ContinuousOn (G σ φ₁ φ₂) (tgt σ φ₁ φ₂) := fun v hv =>
  (contDiffAt_G σ φ₁ φ₂ v hv).continuousAt.continuousWithinAt

/-- The chart `angChart σ` with inverse `G σ φ₁ φ₂`. -/
noncomputable def chart (σ : Equiv.Perm (Fin 4)) (φ₁ φ₂ : ℝ) :
    OpenPartialHomeomorph (Fin 6 → ℝ) (Fin 6 → ℝ) where
  toFun := angChart σ
  invFun := G σ φ₁ φ₂
  source := src φ₁ φ₂ ∩ angChart σ ⁻¹' tgt σ φ₁ φ₂
  target := tgt σ φ₁ φ₂ ∩ G σ φ₁ φ₂ ⁻¹' src φ₁ φ₂
  map_source' := fun w hw => by
    refine ⟨hw.2, ?_⟩
    show G σ φ₁ φ₂ (angChart σ w) ∈ src φ₁ φ₂
    rw [G_angChart σ φ₁ φ₂ w hw.1]
    exact hw.1
  map_target' := fun v hv => by
    refine ⟨hv.2, ?_⟩
    show angChart σ (G σ φ₁ φ₂ v) ∈ tgt σ φ₁ φ₂
    rw [angChart_G σ φ₁ φ₂ v hv.1]
    exact hv.1
  left_inv' := fun w hw => G_angChart σ φ₁ φ₂ w hw.1
  right_inv' := fun v hv => angChart_G σ φ₁ φ₂ v hv.1
  open_source := (continuousOn_angChart σ φ₁ φ₂).isOpen_inter_preimage (isOpen_src φ₁ φ₂)
    (isOpen_tgt σ φ₁ φ₂)
  open_target := (continuousOn_G σ φ₁ φ₂).isOpen_inter_preimage (isOpen_tgt σ φ₁ φ₂)
    (isOpen_src φ₁ φ₂)
  continuousOn_toFun := (continuousOn_angChart σ φ₁ φ₂).mono Set.inter_subset_left
  continuousOn_invFun := (continuousOn_G σ φ₁ φ₂).mono Set.inter_subset_left

/-- `schurTail (angR w) = E` on `angDomain`. -/
lemma schurTail_angR (w : Fin 6 → ℝ) (hw : w ∈ angDomain) : schurTail (angR w) = angE w := by
  have hU : IsUnit (blockU w).det := by
    rw [det_blockU]; exact (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2.1).ne'.isUnit
  have hUT : IsUnit (blockU w)ᵀ.det := by rwa [det_transpose]
  unfold schurTail
  rw [angR_reindex]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockU w)ᵀ, Matrix.mul_nonsing_inv _ hUT, Matrix.one_mul,
    ← Matrix.mul_assoc (blockU w)⁻¹, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul,
    add_sub_cancel_left]

/-- Part (B) of the card. -/
theorem exists_local_chart (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ) (h0 : 0 < w₀ 0)
    (hπ : w₀ 0 < π) (hE : eCoord w₀ = 0) :
    ∃ e : OpenPartialHomeomorph (Fin 6 → ℝ) (Fin 6 → ℝ),
      w₀ ∈ e.source ∧ e.source ⊆ angDomain ∧
      Set.EqOn e (angChart σ) e.source ∧
      AnalyticOnNhd ℝ (angChart σ) e.source ∧
      AnalyticOnNhd ℝ e.symm e.target ∧
      ∀ w ∈ e.source,
        (∀ i, angR w i i = 1) ∧
        corrOfVec (angChart σ w) = (angR w).submatrix σ.symm σ.symm ∧
        schurTail (angR w) = angE w := by
  have h3 : w₀ 3 = 0 := by simpa [eCoord] using congrFun hE 0
  have h5 : w₀ 5 = 0 := by simpa [eCoord] using congrFun hE 2
  have hd : w₀ ∈ angDomain := ⟨h0, hπ, by rw [h3]; norm_num, by rw [h5]; norm_num⟩
  have hpi := Real.pi_pos
  have hsrc : w₀ ∈ src (w₀ 1) (w₀ 2) :=
    ⟨hd, by simp only [sub_self]; linarith, by simp only [sub_self]; linarith,
      by simp only [sub_self]; linarith, by simp only [sub_self]; linarith⟩
  refine ⟨chart σ (w₀ 1) (w₀ 2), ⟨hsrc, ?_⟩, fun w hw => hw.1.1, fun _ _ => rfl,
    fun w hw => (contDiffAt_angChart σ w hw.1.1.2.2.1 hw.1.1.2.2.2).analyticAt,
    fun v hv => (contDiffAt_G σ _ _ v hv.1).analyticAt, fun w hw => ?_⟩
  · show angChart σ w₀ ∈ tgt σ (w₀ 1) (w₀ 2)
    have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    have hc := Real.cos_sq_add_sin_sq (w₀ 0)
    rw [tgt, Set.mem_ofPred_eq, Mv_angChart σ w₀ hd.2.2.1.le hd.2.2.2.le, Vm_angR w₀ hd,
      (angR_entries w₀).1]
    refine ⟨by nlinarith, ?_, ?_⟩ <;>
      simp [blockV, h3, h5] <;> nlinarith [Real.cos_sq_add_sin_sq (w₀ 1),
        Real.cos_sq_add_sin_sq (w₀ 2)]
  · have hwd : w ∈ angDomain := hw.1.1
    exact ⟨angR_diag w hwd.2.2.1.le hwd.2.2.2.le,
      corrOfVec_angChart σ w hwd.2.2.1.le hwd.2.2.2.le, schurTail_angR w hwd⟩

/-! ### Part (A): a rank-two correlation matrix is a point of the chart -/

/-- `rank E = 0` only for `E = 0`. -/
lemma eq_zero_of_rank_eq_zero (E : Matrix (Fin 2) (Fin 2) ℝ) (h : E.rank = 0) : E = 0 := by
  unfold Matrix.rank at h
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have := congrArg (fun f => f (Pi.single j 1) i) h
  simpa [Matrix.mulVec_single_one] using this

/-- A unit vector is `(cos φ, sin φ)` for some `φ`. -/
lemma exists_angle (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ∃ φ, Real.cos φ = a ∧ Real.sin φ = b := by
  have ha1 : -1 ≤ a := by nlinarith
  have ha2 : a ≤ 1 := by nlinarith
  have hb : Real.sqrt (1 - a ^ 2) = |b| := by
    rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 b with hb0 | hb0
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos, hb, abs_of_nonneg hb0]
  · refine ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha1 ha2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hb, abs_of_neg hb0, neg_neg]

/-- A positive semidefinite correlation matrix of rank two has an entry `M₀ⱼ` with `M₀ⱼ² < 1`:
otherwise every column is `±` the first one and the rank is at most one. -/
lemma exists_entry_sq_lt_one (v : Fin 6 → ℝ) (hpsd : (corrOfVec v).PosSemidef)
    (hrank : (corrOfVec v).rank = 2) : ∃ j : Fin 4, j ≠ 0 ∧ corrOfVec v 0 j ^ 2 < 1 := by
  by_contra hcon
  push Not at hcon
  have q : ∀ x : Fin 4 → ℝ, 0 ≤ x ⬝ᵥ corrOfVec v *ᵥ x := fun x => by
    simpa using hpsd.dotProduct_mulVec_nonneg x
  have z : ∀ x : Fin 4 → ℝ, x ⬝ᵥ corrOfVec v *ᵥ x = 0 → corrOfVec v *ᵥ x = 0 := fun x hx =>
    (hpsd.dotProduct_mulVec_zero_iff (x := x)).mp (by simpa using hx)
  -- `c_j ^ 2 = 1` for `j = 1, 2, 3`, and then the column `j` is `c_j` times the first one.
  have q1 := q ![v 0, -1, 0, 0]
  have q2 := q ![v 1, 0, -1, 0]
  have q3 := q ![v 2, 0, 0, -1]
  simp [dotProduct, mulVec, Fin.sum_univ_four, corrOfVec] at q1 q2 q3
  have e1 : v 0 ^ 2 = 1 := le_antisymm (by nlinarith) (hcon 1 (by decide))
  have e2 : v 1 ^ 2 = 1 := le_antisymm (by nlinarith) (hcon 2 (by decide))
  have e3 : v 2 ^ 2 = 1 := le_antisymm (by nlinarith) (hcon 3 (by decide))
  have k1 := z ![v 0, -1, 0, 0] (by
    simp [dotProduct, mulVec, Fin.sum_univ_four, corrOfVec]; nlinarith)
  have k2 := z ![v 1, 0, -1, 0] (by
    simp [dotProduct, mulVec, Fin.sum_univ_four, corrOfVec]; nlinarith)
  have k3 := z ![v 2, 0, 0, -1] (by
    simp [dotProduct, mulVec, Fin.sum_univ_four, corrOfVec]; nlinarith)
  have r := fun (k : (Fin 4 → ℝ)) (hk : k = 0) (i : Fin 4) => congrFun hk i
  have a1 := r _ k1; have a2 := r _ k2; have a3 := r _ k3
  simp [mulVec, dotProduct, Fin.sum_univ_four, corrOfVec, Fin.forall_fin_succ] at a1 a2 a3
  have hM : corrOfVec v = vecMulVec ![1, v 0, v 1, v 2] ![1, v 0, v 1, v 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [corrOfVec, vecMulVec] <;> nlinarith
  have := Matrix.rank_vecMulVec_le ![1, v 0, v 1, v 2] ![1, v 0, v 1, v 2]
  rw [← hM, hrank] at this
  norm_num at this

/-- Part (A) of the card. -/
theorem exists_chart_point (v₀ : Fin 6 → ℝ) (hpsd : (corrOfVec v₀).PosSemidef)
    (hrank : (corrOfVec v₀).rank = 2) :
    ∃ (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ),
      0 < w₀ 0 ∧ w₀ 0 < π ∧ eCoord w₀ = 0 ∧ angChart σ w₀ = v₀ := by
  obtain ⟨j, hj0, hj⟩ := exists_entry_sq_lt_one v₀ hpsd hrank
  obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ σ 1 = j :=
    ⟨Equiv.swap 1 j, Equiv.swap_apply_of_ne_of_ne (by decide) hj0.symm,
      Equiv.swap_apply_left 1 j⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = Mv σ v₀ := ⟨_, rfl⟩
  have hMs : UnitSymm M := hM_def ▸ unitSymm_Mv σ v₀
  have hc : M 0 1 ^ 2 < 1 := by
    rw [hM_def]
    simpa [Mv, hσ0, hσ1] using hj
  have hc1 : -1 < M 0 1 := by nlinarith
  have hc2 : M 0 1 < 1 := by nlinarith
  have hMrank : M.rank = 2 := by
    rw [hM_def, Mv, rank_submatrix]
    exact hrank
  -- `S = 0`, since `rank M = 2 + rank S`.
  have hUdet : IsUnit (Uc (M 0 1)).det := by
    rw [Uc, det_fin_two_of, zero_mul, sub_zero, one_mul]
    exact (sq1_pos hc).ne'.isUnit
  have hrk := FixedPoints.Helpers.N4SchurRank.schur_rank_sum (Uc (M 0 1)) (Vm M) (Sm M) hUdet
  rw [← decomp M hMs hc, rank_submatrix, hMrank] at hrk
  have hS : Sm M = 0 := eq_zero_of_rank_eq_zero _ (by omega)
  have hn : ∀ i : Fin 2, Vm M i 0 ^ 2 + Vm M i 1 ^ 2 = 1 := by
    intro i
    have := congrFun (congrFun hS i) i
    rw [Sm_apply] at this
    fin_cases i <;> simp [hMs.1 2, hMs.1 3] at this ⊢ <;> nlinarith
  obtain ⟨φ₁, hcos1, hsin1⟩ := exists_angle _ _ (hn 0)
  obtain ⟨φ₂, hcos2, hsin2⟩ := exists_angle _ _ (hn 1)
  obtain ⟨w₀, hw₀⟩ : ∃ w : Fin 6 → ℝ, w = ![Real.arccos (M 0 1), φ₁, φ₂, 0, 0, 0] :=
    ⟨_, rfl⟩
  have hU : blockU w₀ = Uc (M 0 1) := by
    simp [blockU, Uc, hw₀, Real.cos_arccos hc1.le hc2.le, Real.sin_arccos, sq1]
  have hV : blockV w₀ = Vm M := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [blockV, hw₀, hcos1, hsin1, hcos2, hsin2]
  have hE : angE w₀ = Sm M := by
    rw [hS]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [angE, symTwo, eCoord, hw₀]
  have hR : angR w₀ = M := by
    have h := angR_reindex w₀
    rw [hU, hV, hE, ← decomp M hMs hc] at h
    have h' := congrArg (fun N => N.submatrix (finSumFinEquiv (m := 2) (n := 2)).symm
      (finSumFinEquiv (m := 2) (n := 2)).symm) h
    simpa [Matrix.submatrix_submatrix] using h'
  have h3 : w₀ 3 ≤ 1 := by simp [hw₀]
  have h5 : w₀ 5 ≤ 1 := by simp [hw₀]
  refine ⟨σ, w₀, ?_, ?_, ?_, ?_⟩
  · simpa [hw₀] using Real.arccos_pos.mpr hc2
  · simpa [hw₀] using Real.arccos_lt_pi.mpr hc1
  · ext i
    fin_cases i <;> simp [eCoord, hw₀]
  · apply corrOfVec_injective
    rw [corrOfVec_angChart σ w₀ h3 h5, hR, hM_def, Mv, submatrix_submatrix]
    simp

end FixedPoints.Helpers.N4Angular
