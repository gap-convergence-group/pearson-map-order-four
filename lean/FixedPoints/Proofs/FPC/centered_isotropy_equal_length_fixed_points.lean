import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
open scoped BigOperators
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.centered_isotropy_equal_length_fixed_points

lemma full_rank_left_inverse {p r : ℕ} (X : Matrix (Fin p) (Fin r) ℝ)
    (h : X.rank = r) : ∃ L : Matrix (Fin r) (Fin p) ℝ, L * X = 1 := by
  have hk : LinearMap.ker X.mulVecLin = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hd := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    change X.rank + _ = _ at hd
    simp only [h, Module.finrank_pi, Fintype.card_fin] at hd
    omega
  obtain ⟨L, hL⟩ := X.mulVecLin.exists_leftInverse_of_injective hk
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  have hh := congrArg LinearMap.toMatrix' hL
  simpa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply'] using hh

lemma cancel_gram {p r : ℕ} (X : Matrix (Fin p) (Fin r) ℝ)
    (hrank : X.rank = r) (A B : Matrix (Fin r) (Fin r) ℝ)
    (h : X * A * Xᵀ = X * B * Xᵀ) : A = B := by
  obtain ⟨L, hL⟩ := full_rank_left_inverse X hrank
  have hLt : Xᵀ * Lᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hL
  have hh := congrArg (fun Z => L * Z * Lᵀ) h
  have reduce : ∀ Z : Matrix (Fin r) (Fin r) ℝ,
      L * (X * Z * Xᵀ) * Lᵀ = Z := by
    intro Z
    calc
      L * (X * Z * Xᵀ) * Lᵀ = (L * X) * Z * (Xᵀ * Lᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = Z := by rw [hL, hLt, Matrix.one_mul, Matrix.mul_one]
  simpa only [reduce] using hh

lemma pearson_equation {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hpos : ∀ i, 0 < rowLen R i) (heq : pearson R = R) :
    R * H p * R = D R * R * D R := by
  ext i j
  have he := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A i j) heq
  simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hi := (hpos i).ne'
  have hj := (hpos j).ne'
  field_simp [hi, hj] at he
  nlinarith [he]

lemma constant_D_product {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (d : ℝ) (hd : ∀ i, rowLen R i = d) :
    D R * R * D R = d ^ 2 • R := by
  ext i j
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, hd,
    Matrix.smul_apply, smul_eq_mul]
  ring

lemma isotropy_of_equation {p r : ℕ} (X : Matrix (Fin p) (Fin r) ℝ)
    (hrank : X.rank = r) (lam : ℝ)
    (h : (X * Xᵀ) * H p * (X * Xᵀ) = lam • (X * Xᵀ)) :
    Xᵀ * H p * X = lam • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  apply cancel_gram X hrank
  simpa only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one] using h

lemma ones_H_zero {p : ℕ} (hp : 0 < p) : onesMat p * H p = 0 := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have ho : onesMat p * onesMat p = (p : ℝ) • onesMat p := by
    ext i j
    simp [onesMat, Matrix.mul_apply]
  rw [H, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ho, smul_smul,
    inv_mul_cancel₀ hp', one_smul, sub_self]

theorem solution :
    ∀ (p r : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r)
    (X : Matrix (Fin p) (Fin r) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ)
    (hrows : ∀ i : Fin p, ∑ j : Fin r, X i j ^ 2 = 1)
    (hR : R = X * Xᵀ),
  (∀ lam : ℝ, 0 < lam →
    Xᵀ * H p * X = lam • (1 : Matrix (Fin r) (Fin r) ℝ) →
      Rᵀ = R ∧ NaturalDomain R ∧
      (∀ i : Fin p, 0 < rowLen R i) ∧
      pearson R = R ∧ R.rank = r ∧
      (∀ i : Fin p, rowLen R i ^ 2 = lam)) ∧
  (∀ d : ℝ, X.rank = r →
    (∀ i : Fin p, 0 < rowLen R i) →
    pearson R = R →
    (∀ i : Fin p, rowLen R i = d) →
      Xᵀ * H p * X = d ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) ∧
  (X.rank = r →
    ((R ∈ FixedPointSet p ∧ EqualRowLengths R) ↔
      ∃ lam : ℝ, 0 < lam ∧
        Xᵀ * H p * X = lam • (1 : Matrix (Fin r) (Fin r) ℝ))) := by
  classical
  intro p r hp hr X R hrows hR
  have hsym : Rᵀ = R := by simp [hR, Matrix.transpose_mul]
  have hpsd : R.PosSemidef := by
    simpa [hR] using Matrix.posSemidef_self_mul_conjTranspose X
  have hdiag : ∀ i, R i i = 1 := by
    intro i
    simpa [hR, Matrix.mul_apply, pow_two] using hrows i
  have forward : ∀ lam : ℝ, 0 < lam →
      Xᵀ * H p * X = lam • (1 : Matrix (Fin r) (Fin r) ℝ) →
      Rᵀ = R ∧ NaturalDomain R ∧ (∀ i, 0 < rowLen R i) ∧
      pearson R = R ∧ R.rank = r ∧ (∀ i, rowLen R i ^ 2 = lam) := by
    intro lam hlam hM
    have hRH : R * H p * R = lam • R := by
      calc
        R * H p * R = X * (Xᵀ * H p * X) * Xᵀ := by
          simp only [hR, Matrix.mul_assoc]
        _ = lam • R := by
          rw [hM]
          simp [Matrix.mul_smul, Matrix.smul_mul, hR]
    have hsq : ∀ i, rowLenSq R i = lam := by
      intro i
      simp [rowLenSq, hRH, hdiag]
    have hlen : ∀ i, rowLen R i = Real.sqrt lam := by
      intro i
      simp [rowLen, hsq]
    have hpos : ∀ i, 0 < rowLen R i := by
      intro i
      rw [hlen]
      exact Real.sqrt_pos.mpr hlam
    have hnot : R ≠ onesMat p := by
      intro heq
      have hz : R * H p * R = 0 := by
        rw [heq, ones_H_zero (by omega), Matrix.zero_mul]
      have hh := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ =>
        A ⟨0, by omega⟩ ⟨0, by omega⟩) hRH
      simp [hz, hdiag] at hh
      exact hlam.ne' hh.symm
    have hpear : pearson R = R := by
      ext i j
      simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul,
        hRH, Matrix.smul_apply, smul_eq_mul, hlen]
      have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      have hs2 := Real.sq_sqrt hlam.le
      field_simp
      rw [hs2]
    have hLX : (lam⁻¹ • (Xᵀ * H p)) * X = 1 := by
      rw [Matrix.smul_mul, hM, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    have hrankX : X.rank = r := by
      apply le_antisymm (Matrix.rank_le_width X)
      have hh := Matrix.rank_mul_le_right (lam⁻¹ • (Xᵀ * H p)) X
      simpa [hLX, Matrix.rank_one] using hh
    refine ⟨hsym, ⟨hpsd, hdiag, hnot⟩, hpos, hpear, ?_, ?_⟩
    · simpa [hR] using hrankX
    · intro i
      rw [hlen, Real.sq_sqrt hlam.le]
  have backward : ∀ d : ℝ, X.rank = r →
      (∀ i, 0 < rowLen R i) → pearson R = R →
      (∀ i, rowLen R i = d) →
      Xᵀ * H p * X = d ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    intro d hrank hpos hpear hd
    apply isotropy_of_equation X hrank
    rw [← hR, pearson_equation R hpos hpear, constant_D_product R d hd]
  refine ⟨forward, backward, ?_⟩
  intro hrank
  constructor
  · rintro ⟨hfixed, hequal⟩
    have hpos := FixedPoints.Goal.every_d_i_is_positive_on p (by omega) R hfixed.1
    let i₀ : Fin p := ⟨0, by omega⟩
    have hd : ∀ i, rowLen R i = rowLen R i₀ := fun i => hequal i i₀
    refine ⟨rowLen R i₀ ^ 2, sq_pos_of_pos (hpos i₀), ?_⟩
    apply isotropy_of_equation X hrank
    rw [← hR, hfixed.2, constant_D_product R (rowLen R i₀) hd]
  · rintro ⟨lam, hlam, hM⟩
    obtain ⟨_, hdom, hpos, hpear, _, hsq⟩ := forward lam hlam hM
    refine ⟨⟨hdom, pearson_equation R hpos hpear⟩, ?_⟩
    intro i j
    have hi := hsq i
    have hj := hsq j
    have hpi := hpos i
    have hpj := hpos j
    nlinarith

end FixedPoints.Proofs.FPC.centered_isotropy_equal_length_fixed_points
