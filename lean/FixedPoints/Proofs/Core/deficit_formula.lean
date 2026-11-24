import FixedPoints.Defs
import FixedPoints.Cards.posEq_existsUnique
open Matrix
open FixedPoints.Core
namespace FixedPoints.Proofs.Core.deficit_formula

lemma kernel_pd {m p : ℕ} (t : Fin m → ℝ) (ht : ∀ a, 0 < t a)
    (hs : (∑ a, t a) < (p : ℝ)) : (K0 p t).PosDef := by
  have hp : (0 : ℝ) < p := lt_of_le_of_lt (Finset.sum_nonneg fun a _ => (ht a).le) hs
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · unfold K0 K
    apply Matrix.isHermitian_one.sub
    change ((1 / (p : ℝ)) • vecMulVec (q t) (q t))ᴴ = _
    simp
  · intro x hx
    have hxpos : 0 < x ⬝ᵥ x := by
      simpa using (dotProduct_star_self_pos_iff.mpr hx)
    have hq : ∑ a, (q t a)^2 = ∑ a, t a := by
      apply Finset.sum_congr rfl
      intro a _
      exact Real.sq_sqrt (ht a).le
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (q t) x
    rw [hq] at hc
    have hxx : (∑ a, x a ^ 2) = x ⬝ᵥ x := by simp [dotProduct, pow_two]
    rw [hxx] at hc
    have hlt : (∑ a, q t a * x a)^2 < (p : ℝ) * (x ⬝ᵥ x) :=
      lt_of_le_of_lt hc (mul_lt_mul_of_pos_right hs hxpos)
    simp only [K0, K, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
      star_trivial, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm x (q t)]
    rw [one_div]
    have hh : (∑ a, q t a * x a)^2 / (p : ℝ) < x ⬝ᵥ x :=
      (div_lt_iff₀ hp).2 (by simpa [mul_comm] using hlt)
    dsimp [dotProduct] at *
    simp only [div_eq_mul_inv] at hh
    nlinarith [hh]

lemma core_spec {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ)
    (hK : K.PosDef) (hα : ∀ a, 0 < α a) :
    (G K α).PosDef ∧ G K α * K * G K α = E α * G K α * E α := by
  have hE : (E α).PosDef := Matrix.PosDef.diagonal fun a => Real.sqrt_pos.2 (hα a)
  have h := FixedPoints.posEq_existsUnique K (E α) hK hE
  simpa only [G, dif_pos h] using Classical.choose_spec h.exists

lemma inverse_core {m : ℕ} (K X D : Matrix (Fin m) (Fin m) ℝ)
    (hX : X.PosDef) (heq : X * K * X = D * X * D) :
    K⁻¹ = X * D⁻¹ * X⁻¹ * D⁻¹ * X := by
  letI := hX.isUnit.invertible
  have h := congrArg (fun A => X * A⁻¹ * X) heq
  simpa only [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_inv_cancel_left_of_invertible,
    Matrix.inv_mul_cancel_left_of_invertible, Matrix.inv_mul_of_invertible, mul_one] using h

lemma col_quad {m : ℕ} (B M : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    B.col i ⬝ᵥ (M *ᵥ B.col i) = (Bᵀ * M * B) i i := by
  exact Matrix.dotProduct_mulVec (B.col i) M (B.col i)

lemma algebra_square {m : ℕ} (K X D : Matrix (Fin m) (Fin m) ℝ)
    (hX : X.PosDef) (hD : Dᵀ = D) (heq : X * K * X = D * X * D)
    (c : ℝ) (i : Fin m) :
    ((c • D⁻¹ - 1) *ᵥ X.col i) ⬝ᵥ
      (X⁻¹ *ᵥ ((c • D⁻¹ - 1) *ᵥ X.col i)) =
      c^2 * K⁻¹ i i - c * (X * D⁻¹) i i - c * (D⁻¹ * X) i i + X i i := by
  letI := hX.isUnit.invertible
  have hXt : Xᵀ = X := by simpa [Matrix.IsHermitian] using hX.isHermitian
  have hi := inverse_core K X D hX heq
  change (((c • D⁻¹ - 1) * X).col i) ⬝ᵥ
    (X⁻¹ *ᵥ (((c • D⁻¹ - 1) * X).col i)) = _
  rw [col_quad]
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_nonsing_inv, hD, hXt]
  have ha : X * (c • D⁻¹ - 1) * X⁻¹ * ((c • D⁻¹ - 1) * X) =
      c^2 • K⁻¹ - c • (X * D⁻¹) - c • (D⁻¹ * X) + X := by
    rw [hi]
    simp only [mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
      smul_smul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
      Matrix.inv_mul_of_invertible]
    module
  rw [ha]
  rfl

theorem solution :
    ∀ {m p : ℕ} (t α : Fin m → ℝ)
  (ht : ∀ a, 0 < t a)
  (htsum : (∑ a, t a) < (p : ℝ))
  (hα : ∀ a, 0 < α a),
  ∀ i : Fin m,
    α i * ((Core.K0 p t)⁻¹) i i - Core.G (Core.K0 p t) α i i =
      dotProduct (Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i)
        ((Core.G (Core.K0 p t) α)⁻¹ *ᵥ
          Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i) ∧
    0 ≤ dotProduct (Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i)
      ((Core.G (Core.K0 p t) α)⁻¹ *ᵥ
        Core.eta (Core.K0 p t) (fun a => Real.sqrt (α a)) i) := by
  intro m p t α ht htsum hα i
  obtain ⟨hG, heq⟩ := core_spec (K0 p t) α (kernel_pd t ht htsum) hα
  have hs : (fun a => Real.sqrt (α a)^2) = α :=
    funext fun a => Real.sq_sqrt (hα a).le
  constructor
  · have hf := algebra_square (K0 p t) (G (K0 p t) α) (E α) hG
      (Matrix.diagonal_transpose _) heq (Real.sqrt (α i)) i
    have hn : Real.sqrt (α i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hα i))
    have hdinv : (E α)⁻¹ = diagonal (fun a => (Real.sqrt (α a))⁻¹) := by
      apply Matrix.inv_eq_left_inv
      simp only [E, diagonal_mul_diagonal]
      have hh : (fun a => (Real.sqrt (α a))⁻¹ * Real.sqrt (α a)) = (fun _ => 1) := by
        funext a
        exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (hα a)))
      rw [hh, diagonal_one]
    have hl : Real.sqrt (α i) * (G (K0 p t) α * (E α)⁻¹) i i = G (K0 p t) α i i := by
      rw [hdinv, Matrix.mul_diagonal]
      field_simp
    have hr : Real.sqrt (α i) * ((E α)⁻¹ * G (K0 p t) α) i i = G (K0 p t) α i i := by
      rw [hdinv, Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [Real.sq_sqrt (hα i).le, hl, hr] at hf
    simpa only [eta, hs, E, sub_self, zero_add, sub_add_cancel] using hf.symm
  · simpa using hG.inv.posSemidef.dotProduct_mulVec_nonneg
      (eta (K0 p t) (fun a => Real.sqrt (α a)) i)

end FixedPoints.Proofs.Core.deficit_formula
