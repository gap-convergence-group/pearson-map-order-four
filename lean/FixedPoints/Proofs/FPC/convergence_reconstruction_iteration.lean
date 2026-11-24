import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.posEq_construction
import FixedPoints.Cards.posEq_existsUnique
open Matrix Filter Topology
open scoped MatrixOrder
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.convergence_reconstruction_iteration

private lemma basis_injective {p r : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) : Function.Injective U.mulVec := by
  intro x y h
  have hh := congrArg (fun v => Uᵀ *ᵥ v) h
  simpa only [mulVec_mulVec, hU, one_mulVec] using hh

private lemma centering_posDef {p r : ℕ} (hp : 0 < p)
    (U : Matrix (Fin p) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (hones : ones p ∉ FixedPoints.range U) : (Uᵀ * H p * U).PosDef := by
  classical
  have hsym : (H p)ᵀ = H p := by
    ext i j
    simp [H, onesMat, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  have hpn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hJJ : onesMat p * onesMat p = (p : ℝ) • onesMat p := by
    ext i j
    simp [onesMat, Matrix.mul_apply]
  have hC : ((p : ℝ)⁻¹ • onesMat p) * ((p : ℝ)⁻¹ • onesMat p) =
      (p : ℝ)⁻¹ • onesMat p := by
    simp [hJJ, smul_smul, hpn]
  have hidem : H p * H p = H p := by
    unfold H
    rw [sub_mul, one_mul, mul_sub, mul_one, hC, sub_self, sub_zero]
  have hker : ∀ x : Fin r → ℝ, (H p * U) *ᵥ x = 0 → x = 0 := by
    intro x hx
    let c : ℝ := (p : ℝ)⁻¹ * ∑ j, (U *ᵥ x) j
    have hc : U *ᵥ x = c • ones p := by
      have hJv : onesMat p *ᵥ (U *ᵥ x) = (∑ j, (U *ᵥ x) j) • ones p := by
        ext i
        simp [onesMat, mulVec, dotProduct, ones]
      have hact : H p *ᵥ (U *ᵥ x) = 0 := by rwa [mulVec_mulVec]
      rw [H, sub_mulVec, one_mulVec, smul_mulVec, hJv, smul_smul] at hact
      exact sub_eq_zero.mp hact
    have hc0 : c = 0 := by
      by_contra hn
      apply hones
      have hm : c • ones p ∈ FixedPoints.range U := hc ▸
        (show U *ᵥ x ∈ FixedPoints.range U from ⟨x, rfl⟩)
      have hh := (FixedPoints.range U).smul_mem c⁻¹ hm
      simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hh
    apply basis_injective U hU
    simp only [hc, hc0, zero_smul, mulVec_zero]
  have hinj : Function.Injective (H p * U).mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    apply hker
    rw [mulVec_sub, h, sub_self]
  have hg := Matrix.PosDef.conjTranspose_mul_self (H p * U) hinj
  have hgram : (H p * U)ᴴ * (H p * U) = Uᵀ * H p * U := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hsym]
    calc
      (Uᵀ * H p) * (H p * U) = Uᵀ * (H p * H p) * U := by
        simp only [Matrix.mul_assoc]
      _ = Uᵀ * H p * U := by rw [hidem]
  rwa [hgram] at hg

private lemma iteration_result {m : ℕ} (K E : Matrix (Fin m) (Fin m) ℝ)
    (hK : K.PosDef) (hE : E.PosDef) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ,
      A.PosDef ∧ A ^ 2 = PosEq.Bmat K E * A * (PosEq.Bmat K E)ᵀ ∧
      (∀ Z : Matrix (Fin m) (Fin m) ℝ,
        Z.PosDef → Z ^ 2 = PosEq.Bmat K E * Z * (PosEq.Bmat K E)ᵀ → Z = A) ∧
      Tendsto (PosEq.Y K E) atTop (𝓝 A) := by
  classical
  let S := CFC.sqrt K
  have hS : S.PosDef := hK.isStrictlyPositive.sqrt.posDef
  let : Invertible S := hS.isUnit.invertible
  have hSS : S * S = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hST : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hIT : (S⁻¹)ᵀ = S⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hET : Eᵀ = E := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hE.isHermitian.eq
  have restore (Z : Matrix (Fin m) (Fin m) ℝ) : S * PosEq.G K Z * S = Z := by
    change S * (S⁻¹ * Z * S⁻¹) * S = Z
    simp [mul_assoc]
  have conjugate (Z : Matrix (Fin m) (Fin m) ℝ) :
      Z * K * Z = E * Z * E ↔
      (S * Z * S) ^ 2 = PosEq.Bmat K E * (S * Z * S) * (PosEq.Bmat K E)ᵀ := by
    change Z * K * Z = E * Z * E ↔
      (S * Z * S) ^ 2 = (S * E * S⁻¹) * (S * Z * S) * (S * E * S⁻¹)ᵀ
    constructor
    · intro hz
      have hh := congrArg (fun W => S * W * S) hz
      simpa [transpose_mul, hST, hIT, hET, ← hSS, pow_two, mul_assoc] using hh
    · intro hz
      have hh := congrArg (fun W => S⁻¹ * W * S⁻¹) hz
      simpa [transpose_mul, hST, hIT, hET, ← hSS, pow_two, mul_assoc] using hh
  obtain ⟨A, hlim, hG, heq⟩ := FixedPoints.posEq_construction K E hK hE
  have hA : A.PosDef := by
    have hh := hG.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_iff_isUnit.mpr hS.isUnit)
    simpa only [conjTranspose_eq_transpose_of_trivial, hST, restore] using hh
  have hAA : A ^ 2 = PosEq.Bmat K E * A * (PosEq.Bmat K E)ᵀ := by
    simpa only [restore] using (conjugate (PosEq.G K A)).mp heq
  refine ⟨A, hA, hAA, ?_, hlim⟩
  intro Z hZ hz
  have hGZ : (PosEq.G K Z).PosDef := by
    change (S⁻¹ * Z * S⁻¹).PosDef
    have hh := hZ.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_iff_isUnit.mpr hS.inv.isUnit)
    simpa only [conjTranspose_eq_transpose_of_trivial, hIT] using hh
  have hZe : PosEq.G K Z * K * PosEq.G K Z = E * PosEq.G K Z * E := by
    apply (conjugate (PosEq.G K Z)).mpr
    simpa only [restore] using hz
  have hsame := (FixedPoints.posEq_existsUnique K E hK hE).unique
    (show (PosEq.G K Z).PosDef ∧ _ from ⟨hGZ, hZe⟩) ⟨hG, heq⟩
  have hh := congrArg (fun W => S * W * S) hsame
  simpa only [restore] using hh

theorem solution :
    ∀ (p r : ℕ) (L : Submodule ℝ (Fin p → ℝ))
  (P D : Matrix (Fin p) (Fin p) ℝ) (U : Matrix (Fin p) (Fin r) ℝ)
  (K E B : Matrix (Fin r) (Fin r) ℝ),
  2 ≤ p → 1 ≤ r → r ≤ p - 1 →
  Module.finrank ℝ L = r → ones p ∉ L →
  IsOrthProj P → FixedPoints.range P = L →
  D = diagonal (fun i => D i i) → (∀ i, 0 < D i i) → D * P = P * D →
  Uᵀ * U = 1 → FixedPoints.range U = L →
  K = Uᵀ * H p * U → E = Uᵀ * D * U → B = PosEq.Bmat K E →
  K.PosDef ∧ E.PosDef ∧
  PosEq.Y K E 0 = 1 ∧
  (∀ n : ℕ, PosEq.Y K E (n + 1) = CFC.sqrt (B * PosEq.Y K E n * Bᵀ)) ∧
  ∃ Ystar : Matrix (Fin r) (Fin r) ℝ,
    Ystar.PosDef ∧ Ystar ^ 2 = B * Ystar * Bᵀ ∧
    (∀ Z : Matrix (Fin r) (Fin r) ℝ,
      Z.PosDef → Z ^ 2 = B * Z * Bᵀ → Z = Ystar) ∧
    Tendsto (PosEq.Y K E) atTop (𝓝 Ystar) ∧
    FPC.reconstruct U D = U * PosEq.G K Ystar * Uᵀ := by
  classical
  intro p r L P D U K E B hp _hr _hrp _hdim hones _hP _hPL hD hd _hDP
    hU hUL hKdef hEdef hBdef
  have hinj := basis_injective U hU
  have hK : K.PosDef := by
    rw [hKdef]
    apply centering_posDef (by omega) U hU
    rwa [hUL]
  have hDpos : D.PosDef := by
    rw [hD]
    exact Matrix.PosDef.diagonal hd
  have hE : E.PosDef := by
    rw [hEdef]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hDpos.conjTranspose_mul_mul_same hinj
  refine ⟨hK, hE, rfl, ?_, ?_⟩
  · intro n
    subst B
    rfl
  obtain ⟨A, hA, hAA, huniq, hlim⟩ := iteration_result K E hK hE
  refine ⟨A, hA, ?_, ?_, hlim, ?_⟩
  · simpa only [hBdef] using hAA
  · simpa only [hBdef] using huniq
  · have hex : ∃ Z, Tendsto (PosEq.Y K E) atTop (𝓝 Z) := ⟨A, hlim⟩
    have hchoose : Classical.choose hex = A :=
      tendsto_nhds_unique (Classical.choose_spec hex) hlim
    simp only [FPC.reconstruct, ← hKdef, ← hEdef, dite_eq_left hex, hchoose]

end FixedPoints.Proofs.FPC.convergence_reconstruction_iteration
