import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.posEq_construction
open Matrix Filter Topology
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.normalized_reconstruction_produces_pearson_fixed_points

lemma projection_fixes {p r : ℕ}
    (P : Matrix (Fin p) (Fin p) ℝ) (U : Matrix (Fin p) (Fin r) ℝ)
    (hP : P * P = P) (hR : range U ≤ range P) : P * U = U := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have hm := hR (LinearMap.mem_range_self U.mulVecLin (Pi.single j 1))
  obtain ⟨v, hv⟩ := hm
  change P *ᵥ v = U *ᵥ Pi.single j 1 at hv
  rw [← Matrix.mulVec_mulVec, ← hv, Matrix.mulVec_mulVec, hP]

lemma basis_fixes {p r : ℕ}
    (U : Matrix (Fin p) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    {v : Fin p → ℝ} (hv : v ∈ range U) : (U * Uᵀ) *ᵥ v = v := by
  obtain ⟨w, rfl⟩ := hv
  change (U * Uᵀ) *ᵥ (U *ᵥ w) = U *ᵥ w
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]

lemma diagonal_intertwines {p r : ℕ}
    (P : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ)
    (U : Matrix (Fin p) (Fin r) ℝ)
    (hP : P * P = P) (hR : range P = range U)
    (hc : diagonal d * P = P * diagonal d) (hU : Uᵀ * U = 1) :
    diagonal d * U = U * (Uᵀ * diagonal d * U) := by
  have hPU : P * U = U := projection_fixes P U hP (le_of_eq hR.symm)
  have hPD : P * (diagonal d * U) = diagonal d * U := by
    rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, hPU]
  have hfix : (U * Uᵀ) * (diagonal d * U) = diagonal d * U := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec]
    apply basis_fixes U hU
    rw [← hR]
    refine ⟨(diagonal d * U) *ᵥ Pi.single j 1, ?_⟩
    change P *ᵥ ((diagonal d * U) *ᵥ Pi.single j 1) = _
    rw [Matrix.mulVec_mulVec, hPD]
  simpa only [Matrix.mul_assoc] using hfix.symm

lemma normalize_equation {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ) (κ : ℝ)
    (hd : ∀ i, 0 < d i) (hκ : 0 < κ)
    (hdiag : ∀ i, A i i = κ)
    (heq : A * H p * A = diagonal d * A * diagonal d) :
    let R := κ⁻¹ • A
    R * H p * R = D R * R * D R := by
  dsimp only
  have hentry (i j : Fin p) :
      ((κ⁻¹ • A) * H p * (κ⁻¹ • A)) i j =
        κ⁻¹ * κ⁻¹ * (d i * A i j * d j) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, heq]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    ring
  have hlen (i : Fin p) : rowLen (κ⁻¹ • A) i = d i / Real.sqrt κ := by
    unfold rowLen rowLenSq
    rw [hentry, hdiag]
    have he : κ⁻¹ * κ⁻¹ * (d i * κ * d i) = d i ^ 2 / κ := by
      field_simp
    rw [he, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hd i).le]
  ext i j
  rw [hentry]
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, hlen,
    Matrix.smul_apply, smul_eq_mul]
  have hs : Real.sqrt κ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hκ)
  have hs2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  field_simp
  rw [hs2]
  ring

theorem solution :
    ∀ (p r : ℕ) (L : Submodule ℝ (Fin p → ℝ))
    (P : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ)
    (U : Matrix (Fin p) (Fin r) ℝ) (κ : ℝ),
  2 ≤ p → 1 ≤ r → r ≤ p - 1 →
  Module.finrank ℝ L = r → ones p ∉ L →
  IsOrthProj P → range P = L →
  (∀ i, 0 < d i) → diagonal d * P = P * diagonal d →
  Uᵀ * U = 1 → range U = L →
  (Uᵀ * H p * U).PosDef →
  (Uᵀ * diagonal d * U).PosDef →
  (∃ Ystar : Matrix (Fin r) (Fin r) ℝ,
    Tendsto (PosEq.Y (Uᵀ * H p * U) (Uᵀ * diagonal d * U))
      atTop (nhds Ystar)) →
  (∀ i, FPC.reconstruct U (diagonal d) i i = κ) → 0 < κ →
  κ⁻¹ • FPC.reconstruct U (diagonal d) ∈ FixedPointSet p := by
  classical
  intro p r L P d U κ hp hr hrp hdim hones hP hPL hd hc hU hUL hK hE hconv hdiag hκ
  obtain ⟨Y, hYlim, hG, hGeq⟩ :=
    FixedPoints.posEq_construction (Uᵀ * H p * U) (Uᵀ * diagonal d * U) hK hE
  let G := PosEq.G (Uᵀ * H p * U) Y
  have hrec : FPC.reconstruct U (diagonal d) = U * G * Uᵀ := by
    unfold FPC.reconstruct
    rw [dite_eq_left hconv]
    have hy := tendsto_nhds_unique (Classical.choose_spec hconv) hYlim
    rw [hy]
  have hDU := diagonal_intertwines P d U hP.1 (hPL.trans hUL.symm) hc hU
  have hUD : Uᵀ * diagonal d = (Uᵀ * diagonal d * U) * Uᵀ := by
    have ht := congrArg Matrix.transpose hDU
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc] using ht
  have heq : (U * G * Uᵀ) * H p * (U * G * Uᵀ) =
      diagonal d * (U * G * Uᵀ) * diagonal d := by
    calc
      _ = U * (G * (Uᵀ * H p * U) * G) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = U * ((Uᵀ * diagonal d * U) * G * (Uᵀ * diagonal d * U)) * Uᵀ := by
        rw [hGeq]
      _ = diagonal d * (U * G * Uᵀ) * diagonal d := by
        calc
          _ = (U * (Uᵀ * diagonal d * U)) * G *
              ((Uᵀ * diagonal d * U) * Uᵀ) := by simp only [Matrix.mul_assoc]
          _ = diagonal d * (U * G * Uᵀ) * diagonal d := by
            rw [← hDU, ← hUD]
            simp only [Matrix.mul_assoc]
  have hpsd : (FPC.reconstruct U (diagonal d)).PosSemidef := by
    rw [hrec]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.posSemidef.mul_mul_conjTranspose_same U
  have hne : κ⁻¹ • FPC.reconstruct U (diagonal d) ≠ onesMat p := by
    intro hbad
    apply hones
    rw [← hUL]
    let i : Fin p := ⟨0, by omega⟩
    refine ⟨κ⁻¹ • ((G * Uᵀ) *ᵥ Pi.single i 1), ?_⟩
    change U *ᵥ (κ⁻¹ • ((G * Uᵀ) *ᵥ Pi.single i 1)) = ones p
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← hrec, ← Matrix.smul_mulVec, hbad]
    rw [Matrix.mulVec_single_one]
    rfl
  refine ⟨⟨hpsd.smul (inv_nonneg.mpr hκ.le), ?_, hne⟩, ?_⟩
  · intro i
    simp only [Matrix.smul_apply, smul_eq_mul, hdiag, inv_mul_cancel₀ hκ.ne']
  · apply normalize_equation _ d κ hd hκ hdiag
    simpa only [hrec] using heq

end FixedPoints.Proofs.FPC.normalized_reconstruction_produces_pearson_fixed_points
