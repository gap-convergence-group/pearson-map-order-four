import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.Normal.local_conditions_for_a_fixed_point
import FixedPoints.Cards.posEq_existsUnique

open Matrix

namespace FixedPoints.Helpers.SameRange

namespace AuxDataFacts
lemma symm_vec {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : Pᵀ = P) (x : Fin p → ℝ) : x ᵥ* P = P *ᵥ x := by
  rw [← mulVec_transpose, hP]

lemma proj_dir {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (hP : IsOrthProj P) : P *ᵥ Group.dir P = Group.dir P := by
  simp only [Group.dir, mulVec_smul, mulVec_mulVec, hP.1]

lemma proj_mean {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (hP : IsOrthProj P) : Group.mean P = ones p ⬝ᵥ (P *ᵥ ones p) := by
  unfold Group.mean
  rw [dotProduct_comm, dotProduct_mulVec, symm_vec hP.2, mulVec_mulVec, hP.1, dotProduct_comm]

lemma dir_norm {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (ht : 0 < Group.mean P) : Group.dir P ⬝ᵥ Group.dir P = 1 := by
  simp only [Group.dir, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  change (Real.sqrt (Group.mean P))⁻¹ * ((Real.sqrt (Group.mean P))⁻¹ * Group.mean P) = 1
  have hn := ne_of_gt (Real.sqrt_pos.mpr ht)
  field_simp
  exact (Real.sq_sqrt ht.le).symm

lemma dir_ones {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (hP : IsOrthProj P) : Group.dir P ⬝ᵥ ones p = Real.sqrt (Group.mean P) := by
  rw [Group.dir, smul_dotProduct, smul_eq_mul, dotProduct_comm, ← proj_mean P hP]
  by_cases ht : Group.mean P = 0
  · simp [ht]
  · have hs := Real.sq_sqrt (Group.mean_nonneg P)
    have hn : Real.sqrt (Group.mean P) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide)] at hs
      exact ht hs.symm
    apply (mul_left_cancel₀ hn)
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    nlinarith [hs]

noncomputable def residual {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) :=
  P - vecMulVec (Group.dir P) (Group.dir P)

lemma residual_symm {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (hP : IsOrthProj P) : (residual P)ᵀ = residual P := by
  simp [residual, hP.2]

lemma residual_dir {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (hP : IsOrthProj P) : residual P *ᵥ Group.dir P = 0 := by
  by_cases ht : Group.mean P = 0
  · simp [Group.dir_of_mean_eq_zero ht]
  · have hp : 0 < Group.mean P := lt_of_le_of_ne (Group.mean_nonneg P) (Ne.symm ht)
    simp [residual, sub_mulVec, proj_dir P hP, vecMulVec_mulVec, dir_norm P hp]

lemma residual_sq {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (hP : IsOrthProj P) : residual P * residual P = residual P := by
  have hpw := proj_dir P hP
  have hwp := symm_vec hP.2 (Group.dir P)
  by_cases ht : Group.mean P = 0
  · simpa [residual, Group.dir_of_mean_eq_zero ht] using hP.1
  · have hp : 0 < Group.mean P := lt_of_le_of_ne (Group.mean_nonneg P) (Ne.symm ht)
    simp only [residual, mul_sub, sub_mul, hP.1, mul_vecMulVec, vecMulVec_mul,
      hpw, hwp, vecMulVec_mulVec, dir_norm P hp, op_smul_eq_smul, one_smul]
    abel

lemma residual_ones {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (hP : IsOrthProj P) : residual P *ᵥ ones p = 0 := by
  by_cases ht : Group.mean P = 0
  · have hz : P *ᵥ ones p = 0 := dotProduct_self_eq_zero.mp ht
    simp [residual, Group.dir_of_mean_eq_zero ht, hz]
  · have hp : 0 < Group.mean P := lt_of_le_of_ne (Group.mean_nonneg P) (Ne.symm ht)
    have hn := ne_of_gt (Real.sqrt_pos.mpr hp)
    rw [residual, sub_mulVec, vecMulVec_mulVec, dir_ones P hP]
    simp only [op_smul_eq_smul, Group.dir, smul_smul, mul_inv_cancel₀ hn,
      one_smul, sub_self]

lemma supported_zero {p s : ℕ} {grp : Fin p → Fin s} {a : Fin s}
    {P : Matrix (Fin p) (Fin p) ℝ} (hs : Group.SupportedOn grp a P)
    {i j : Fin p} (hi : grp i ≠ a) : P i j = 0 := by
  by_contra h
  exact hi (hs i j h).1

lemma dir_supported {p s : ℕ} {grp : Fin p → Fin s} {a : Fin s}
    {P : Matrix (Fin p) (Fin p) ℝ} (hs : Group.SupportedOn grp a P)
    {i : Fin p} (hi : grp i ≠ a) : Group.dir P i = 0 := by
  simp [Group.dir, mulVec, dotProduct, supported_zero hs hi]

lemma residual_supported {p s : ℕ} {grp : Fin p → Fin s} {a : Fin s}
    {P : Matrix (Fin p) (Fin p) ℝ} (hs : Group.SupportedOn grp a P) :
    Group.SupportedOn grp a (residual P) := by
  intro i j hij
  constructor
  · by_contra hi
    exact hij (by simp [residual, vecMulVec, supported_zero hs hi, dir_supported hs hi])
  · by_contra hj
    have hz : P i j = 0 := by
      by_contra h
      exact hj (hs i j h).2
    exact hij (by simp [residual, vecMulVec, hz, dir_supported hs hj])

lemma supported_mul_zero {p s : ℕ} {grp : Fin p → Fin s} {a b : Fin s}
    {P Q : Matrix (Fin p) (Fin p) ℝ} (hP : Group.SupportedOn grp a P)
    (hQ : Group.SupportedOn grp b Q) (hab : a ≠ b) : P * Q = 0 := by
  ext i j
  change ∑ k, P i k * Q k j = 0
  apply Finset.sum_eq_zero
  intro k _
  by_cases hp : P i k = 0
  · simp [hp]
  · have hk := (hP i k hp).2
    rw [supported_zero hQ (by simpa [hk] using hab), mul_zero]

lemma supported_mulVec_zero {p s : ℕ} {grp : Fin p → Fin s} {a b : Fin s}
    {P Q : Matrix (Fin p) (Fin p) ℝ} (hP : Group.SupportedOn grp a P)
    (hQ : Group.SupportedOn grp b Q) (hab : a ≠ b) : P *ᵥ Group.dir Q = 0 := by
  simp only [Group.dir, mulVec_smul, mulVec_mulVec, supported_mul_zero hP hQ hab,
    zero_mulVec, smul_zero]


open FixedPoints.Core in
lemma core_kernel_pos {m p : ℕ} (t : Fin m → ℝ) (ht : ∀ a, 0 < t a)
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

open FixedPoints.Core in
lemma core_eq_spec {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ)
    (hK : K.PosDef) (hα : ∀ a, 0 < α a) :
    (G K α).PosDef ∧ G K α * K * G K α = E α * G K α * E α := by
  have hE : (E α).PosDef := Matrix.PosDef.diagonal fun a => Real.sqrt_pos.2 (hα a)
  have h := FixedPoints.posEq_existsUnique K (E α) hK hE
  simpa only [G, dif_pos h] using Classical.choose_spec h.exists

section Data
variable {p : ℕ} (D : Group.Data p)

noncomputable def bulk : Matrix (Fin p) (Fin p) ℝ :=
  ∑ a, (D.d a ^ 2) • residual (D.P a)

noncomputable def W : Matrix (Fin p) (Fin D.J.card) ℝ :=
  fun i k => Group.dir (D.P (D.coreEmb k)) i

noncomputable def S : Matrix (Fin p) (Fin p) ℝ := diagonal fun i => D.d (D.grp i)

lemma core_mem (k : Fin D.J.card) : D.coreEmb k ∈ D.J :=
  Finset.orderEmbOfFin_mem _ _ _

lemma core_range : Set.range D.coreEmb = (D.J : Set (Fin D.s)) := by
  ext a
  simp [Group.Data.coreEmb]

lemma core_sum {M : Type*} [AddCommMonoid M] (f : Fin D.s → M)
    (hf : ∀ a, a ∉ D.J → f a = 0) : ∑ k, f (D.coreEmb k) = ∑ a, f a := by
  apply Fintype.sum_of_injective D.coreEmb D.coreEmb.injective
  · simpa only [core_range, Finset.mem_coe] using hf
  · intro k
    rfl

lemma Gfull_core (k l : Fin D.J.card) :
    D.Gfull (D.coreEmb k) (D.coreEmb l) = D.coreG k l := by
  rw [Group.Data.Gfull, dif_pos ⟨core_mem D k, core_mem D l⟩]
  change D.coreG ((D.J.orderIsoOfFin rfl).symm ((D.J.orderIsoOfFin rfl) k))
    ((D.J.orderIsoOfFin rfl).symm ((D.J.orderIsoOfFin rfl) l)) = _
  rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]

lemma R_decomp : D.R = bulk D + W D * D.coreG * (W D)ᵀ := by
  unfold Group.Data.R bulk residual
  congr 1
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, W, vecMulVec_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  have hinner : ∀ a, (∑ l, D.Gfull a (D.coreEmb l) *
      (Group.dir (D.P a) i * Group.dir (D.P (D.coreEmb l)) j)) =
      ∑ b, D.Gfull a b * (Group.dir (D.P a) i * Group.dir (D.P b) j) := by
    intro a
    apply core_sum D (fun b => D.Gfull a b * (Group.dir (D.P a) i * Group.dir (D.P b) j))
    intro b hb
    rw [D.Gfull_of_not_mem_right a hb, zero_mul]
  simp_rw [← hinner]
  rw [← core_sum D (fun a => ∑ l, D.Gfull a (D.coreEmb l) *
    (Group.dir (D.P a) i * Group.dir (D.P (D.coreEmb l)) j)) (by
      intro a ha
      simp [D.Gfull_of_not_mem_left _ ha])]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [Gfull_core]
  ring

lemma W_gram (hD : D.Valid) : (W D)ᵀ * W D = 1 := by
  ext k l
  change Group.dir (D.P (D.coreEmb k)) ⬝ᵥ Group.dir (D.P (D.coreEmb l)) = _
  by_cases hkl : k = l
  · subst l
    have ht : 0 < Group.mean (D.P (D.coreEmb k)) := (Finset.mem_filter.mp (core_mem D k)).2
    simp [dir_norm _ ht]
  · rw [Matrix.one_apply_ne hkl]
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : D.grp i = D.coreEmb k
    · have hil : D.grp i ≠ D.coreEmb l := by
        rw [hi]
        exact fun h => hkl (D.coreEmb.injective h)
      rw [dir_supported (hD.1 _).2.1 hil, mul_zero]
    · rw [dir_supported (hD.1 _).2.1 hi, zero_mul]

lemma W_ones (hD : D.Valid) : (W D)ᵀ *ᵥ ones p = Core.q D.coreT := by
  ext k
  exact dir_ones _ (hD.1 _).1

lemma W_H (hD : D.Valid) : (W D)ᵀ * H p * W D = Core.K0 p D.coreT := by
  have ho : onesMat p = vecMulVec (ones p) (ones p) := by ext i j; simp [onesMat, ones, vecMulVec]
  rw [H, ho, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, W_gram D hD, W_ones D hD]
  rw [← mulVec_transpose, W_ones D hD]
  simp [Core.K0, Core.K, one_div]

lemma bulk_symm (hD : D.Valid) : (bulk D)ᵀ = bulk D := by
  simp only [bulk, transpose_sum, transpose_smul, residual_symm _ (hD.1 _).1]

lemma bulk_ones (hD : D.Valid) : bulk D *ᵥ ones p = 0 := by
  simp only [bulk, sum_mulVec, smul_mulVec, residual_ones _ (hD.1 _).1,
    smul_zero, Finset.sum_const_zero]

lemma bulk_W (hD : D.Valid) : bulk D * W D = 0 := by
  ext i k
  change (bulk D *ᵥ Group.dir (D.P (D.coreEmb k))) i = 0
  suffices bulk D *ᵥ Group.dir (D.P (D.coreEmb k)) = 0 by rw [this]; rfl
  simp only [bulk, sum_mulVec, smul_mulVec]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a = D.coreEmb k
  · subst a
    rw [residual_dir _ (hD.1 _).1, smul_zero]
  · rw [supported_mulVec_zero (residual_supported (hD.1 _).2.1) (hD.1 _).2.1 ha,
      smul_zero]

lemma S_residual (hD : D.Valid) (a : Fin D.s) :
    S D * residual (D.P a) = D.d a • residual (D.P a) := by
  ext i j
  by_cases hi : D.grp i = a
  · simp [S, diagonal_mul, hi]
  · simp [S, diagonal_mul, supported_zero (residual_supported (hD.1 _).2.1) hi]

lemma residual_S (hD : D.Valid) (a : Fin D.s) :
    residual (D.P a) * S D = D.d a • residual (D.P a) := by
  have h := congrArg Matrix.transpose (S_residual D hD a)
  simpa only [transpose_mul, residual_symm _ (hD.1 _).1, S, diagonal_transpose,
    transpose_smul] using h

lemma residual_bulk (hD : D.Valid) (a : Fin D.s) :
    residual (D.P a) * bulk D = D.d a ^ 2 • residual (D.P a) := by
  classical
  simp only [bulk, Matrix.mul_sum, Matrix.mul_smul]
  rw [Finset.sum_eq_single a]
  · rw [residual_sq _ (hD.1 _).1]
  · intro b _ hab
    rw [supported_mul_zero (residual_supported (hD.1 _).2.1)
      (residual_supported (hD.1 _).2.1) (Ne.symm hab), smul_zero]
  · simp

lemma bulk_sq (hD : D.Valid) : bulk D * bulk D = S D * bulk D * S D := by
  calc
    bulk D * bulk D = ∑ a, D.d a ^ 2 • (D.d a ^ 2 • residual (D.P a)) := by
      conv_lhs => lhs; unfold bulk
      simp only [Matrix.sum_mul, Matrix.smul_mul, residual_bulk D hD]
    _ = S D * bulk D * S D := by
      simp only [bulk, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, S_residual D hD, residual_S D hD, smul_smul]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      ring

lemma S_W (hD : D.Valid) : S D * W D = W D * Core.E D.coreAlpha := by
  ext i k
  have hd : Real.sqrt (D.coreAlpha k) = D.d (D.coreEmb k) := by
    exact Real.sqrt_sq (hD.2.1 _).le
  simp only [S, diagonal_mul, Core.E, mul_diagonal, W, hd]
  by_cases hi : D.grp i = D.coreEmb k
  · rw [hi, mul_comm]
  · rw [dir_supported (hD.1 _).2.1 hi, mul_zero, zero_mul]

lemma core_equation (hD : D.Valid) :
    D.coreG * Core.K0 p D.coreT * D.coreG =
      Core.E D.coreAlpha * D.coreG * Core.E D.coreAlpha := by
  have ht : ∀ k, 0 < D.coreT k := fun k => (Finset.mem_filter.mp (core_mem D k)).2
  have hsum : ∑ k, D.coreT k < (p : ℝ) := by
    change ∑ k, Group.mean (D.P (D.coreEmb k)) < (p : ℝ)
    rw [core_sum D (fun a => Group.mean (D.P a))
      (fun a ha => (D.not_mem_J_iff a).mp ha)]
    exact hD.2.2
  exact (core_eq_spec _ _ (core_kernel_pos _ ht hsum)
    (fun k => sq_pos_of_pos (hD.2.1 _))).2

lemma bulk_H (hD : D.Valid) : bulk D * H p = bulk D := by
  have ho : onesMat p = vecMulVec (ones p) (ones p) := by
    ext i j
    simp [onesMat, ones, vecMulVec]
  rw [H, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ho,
    mul_vecMulVec, bulk_ones D hD]
  simp

lemma reconstructed_equation (hD : D.Valid) : D.R * H p * D.R = S D * D.R * S D := by
  let B := bulk D
  let U := W D
  let G := D.coreG
  let E := Core.E D.coreAlpha
  let C := U * G * Uᵀ
  have hBH : B * H p = B := bulk_H D hD
  have hHB : H p * B = B := by
    have h := congrArg Matrix.transpose hBH
    have hh : (H p)ᵀ = H p := by
      have ho : (onesMat p)ᵀ = onesMat p := rfl
      simp only [H, transpose_sub, transpose_one, transpose_smul, ho]
    simpa only [transpose_mul, bulk_symm D hD, B, hh] using h
  have hUB : Uᵀ * B = 0 := by
    have h := congrArg Matrix.transpose (bulk_W D hD)
    simpa only [transpose_mul, bulk_symm D hD, transpose_zero] using h
  have hBC : B * C = 0 := by
    dsimp [B, C, U]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, bulk_W D hD, Matrix.zero_mul,
      Matrix.zero_mul]
  have hCB : C * B = 0 := by
    dsimp [C]
    rw [Matrix.mul_assoc, hUB, Matrix.mul_zero]
  have hUS : Uᵀ * S D = E * Uᵀ := by
    have h := congrArg Matrix.transpose (S_W D hD)
    simpa only [transpose_mul, S, diagonal_transpose, Core.E, U, E] using h
  have hCHC : C * H p * C = S D * C * S D := by
    calc
      C * H p * C = U * (G * (Uᵀ * H p * U) * G) * Uᵀ := by
        simp only [C, Matrix.mul_assoc]
      _ = U * (E * G * E) * Uᵀ := by rw [W_H D hD, core_equation D hD]
      _ = (S D * U) * G * (Uᵀ * S D) := by
        rw [S_W D hD, hUS]
        simp only [U, E, Matrix.mul_assoc]
      _ = S D * C * S D := by simp only [C, Matrix.mul_assoc]
  rw [R_decomp D]
  change (B + C) * H p * (B + C) = S D * (B + C) * S D
  calc
    (B + C) * H p * (B + C) = B * B + C * H p * C := by
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hBH,
        hBC, Matrix.mul_assoc C (H p) B, hHB, hCB]
      simp
    _ = S D * B * S D + S D * C * S D := by rw [bulk_sq D hD, hCHC]
    _ = S D * (B + C) * S D := by rw [Matrix.mul_add, Matrix.add_mul]


end Data

section Data
variable {p : ℕ} (D : Group.Data p)

lemma sum_group {V : Type*} [AddCommMonoid V] (i : Fin p) (f : Fin D.s → V)
    (hz : ∀ a, a ≠ D.grp i → f a = 0) : ∑ a, f a = f (D.grp i) := by
  exact Finset.sum_eq_single _ (fun a _ ha => hz a ha) (by simp)

lemma R_diag (hD : D.Valid) (i : Fin p) : D.R i i =
    D.d (D.grp i) ^ 2 *
      (D.P (D.grp i) i i - Group.dir (D.P (D.grp i)) i ^ 2) +
    D.Gfull (D.grp i) (D.grp i) * Group.dir (D.P (D.grp i)) i ^ 2 := by
  have hw : ∀ a, a ≠ D.grp i → Group.dir (D.P a) i = 0 :=
    fun a ha => dir_supported (hD.1 a).2.1 (Ne.symm ha)
  have hp : ∀ a, a ≠ D.grp i → D.P a i i = 0 := by
    intro a ha
    by_contra hn
    exact ha ((hD.1 a).2.1 i i hn).1.symm
  simp only [Group.Data.R, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, vecMulVec_apply]
  rw [sum_group D i _ (by intro a ha; simp [hw a ha, hp a ha])]
  rw [sum_group D i _ (by intro a ha; simp [hw a ha])]
  rw [sum_group D i _ (by intro a ha; simp [hw a ha])]
  ring


end Data

section RangeData
variable {p : ℕ} (D : Group.Data p)

lemma core_pos (hD : D.Valid) : D.coreG.PosDef := by
  have ht : ∀ k, 0 < D.coreT k := fun k => (Finset.mem_filter.mp (core_mem D k)).2
  have hsum : ∑ k, D.coreT k < (p : ℝ) := by
    change ∑ k, Group.mean (D.P (D.coreEmb k)) < (p : ℝ)
    rw [core_sum D (fun a => Group.mean (D.P a))
      (fun a ha => (D.not_mem_J_iff a).mp ha)]
    exact hD.2.2
  exact (core_eq_spec _ _ (core_kernel_pos _ ht hsum)
    (fun k => sq_pos_of_pos (hD.2.1 _))).1

lemma sum_P_mul_P (hD : D.Valid) (a : Fin D.s) :
    (∑ b, D.P b) * D.P a = D.P a := by
  classical
  rw [Matrix.sum_mul, Finset.sum_eq_single a]
  · exact (hD.1 a).1.1
  · intro b _ hba
    exact supported_mul_zero (hD.1 b).2.1 (hD.1 a).2.1 hba
  · simp

lemma sum_P_dir (hD : D.Valid) (a : Fin D.s) :
    (∑ b, D.P b) *ᵥ Group.dir (D.P a) = Group.dir (D.P a) := by
  simp only [Group.dir, mulVec_smul, mulVec_mulVec, sum_P_mul_P D hD a]

lemma sum_P_residual (hD : D.Valid) (a : Fin D.s) :
    (∑ b, D.P b) * residual (D.P a) = residual (D.P a) := by
  rw [residual, Matrix.mul_sub, sum_P_mul_P D hD, mul_vecMulVec, sum_P_dir D hD]

lemma sum_P_W (hD : D.Valid) : (∑ a, D.P a) * W D = W D := by
  ext i k
  exact congrFun (sum_P_dir D hD (D.coreEmb k)) i

lemma sum_P_R (hD : D.Valid) : (∑ a, D.P a) * D.R = D.R := by
  have hb : (∑ a, D.P a) * bulk D = bulk D := by
    simp only [bulk, Matrix.mul_sum, Matrix.mul_smul, sum_P_residual D hD]
  rw [R_decomp D, Matrix.mul_add, hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    sum_P_W D hD]

lemma residual_W (hD : D.Valid) (a : Fin D.s) : residual (D.P a) * W D = 0 := by
  ext i k
  change (residual (D.P a) *ᵥ Group.dir (D.P (D.coreEmb k))) i = 0
  by_cases ha : a = D.coreEmb k
  · rw [ha, residual_dir _ (hD.1 _).1]
    rfl
  · rw [supported_mulVec_zero (residual_supported (hD.1 _).2.1) (hD.1 _).2.1 ha]
    rfl

lemma R_residual (hD : D.Valid) (a : Fin D.s) :
    D.R * residual (D.P a) = D.d a ^ 2 • residual (D.P a) := by
  have hb : bulk D * residual (D.P a) = D.d a ^ 2 • residual (D.P a) := by
    simpa only [transpose_mul, bulk_symm D hD, residual_symm _ (hD.1 _).1,
      transpose_smul] using congrArg Matrix.transpose (residual_bulk D hD a)
  have hw : (W D)ᵀ * residual (D.P a) = 0 := by
    simpa only [transpose_mul, residual_symm _ (hD.1 _).1, transpose_zero]
      using congrArg Matrix.transpose (residual_W D hD a)
  rw [R_decomp D, Matrix.add_mul, hb, Matrix.mul_assoc, hw, Matrix.mul_zero, add_zero]

lemma R_W (hD : D.Valid) : D.R * W D = W D * D.coreG := by
  rw [R_decomp D, Matrix.add_mul, bulk_W D hD, Matrix.mul_assoc,
    W_gram D hD, Matrix.mul_one, zero_add]

lemma W_outer : W D * (W D)ᵀ =
    ∑ a, vecMulVec (Group.dir (D.P a)) (Group.dir (D.P a)) := by
  rw [← core_sum D (fun a => vecMulVec (Group.dir (D.P a)) (Group.dir (D.P a))) (by
    intro a ha
    simp [Group.dir_of_mean_eq_zero ((D.not_mem_J_iff a).mp ha)])]
  ext i j
  simp [Matrix.mul_apply, W, vecMulVec_apply, Matrix.sum_apply]

lemma sum_P_decomp : (∑ a, D.P a) = (∑ a, residual (D.P a)) + W D * (W D)ᵀ := by
  rw [W_outer D]
  simp only [residual, Finset.sum_sub_distrib, sub_add_cancel]

lemma R_right_inverse (hD : D.Valid) :
    D.R * ((∑ a, (D.d a ^ 2)⁻¹ • residual (D.P a)) +
      W D * D.coreG⁻¹ * (W D)ᵀ) = ∑ a, D.P a := by
  have hg : D.coreG * D.coreG⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (core_pos D hD).isUnit)
  rw [Matrix.mul_add, Matrix.mul_sum]
  simp only [Matrix.mul_smul, R_residual D hD, smul_smul,
    inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos (hD.2.1 _))), one_smul]
  rw [← Matrix.mul_assoc D.R, ← Matrix.mul_assoc D.R, R_W D hD,
    Matrix.mul_assoc (W D), hg, Matrix.mul_one, ← sum_P_decomp D]

end RangeData

end AuxDataFacts

open AuxDataFacts


/-- For valid grouped data the supports of the `P a` are disjoint, so `∑ a, P a` is again an
orthogonal projection. -/
theorem data_isOrthProj_sum {p : ℕ} (D : Group.Data p) (hD : D.Valid) :
    IsOrthProj (∑ a, D.P a) := by
  classical
  constructor
  · rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_sum, Finset.sum_eq_single a]
    · exact (hD.1 a).1.1
    · intro b _ hab
      exact supported_mul_zero (hD.1 a).2.1 (hD.1 b).2.1 (Ne.symm hab)
    · simp
  · simp only [transpose_sum, (hD.1 _).1.2]

/-- The assembled matrix `D.R` has the same range as the projection `∑ a, D.P a`
(`R = ∑ α_a (P_a - d_a d_aᵀ) + W G Wᵀ` with `G ≻ 0` and `d_a ∈ range P_a`). -/
theorem data_range_R {p : ℕ} (D : Group.Data p) (hD : D.Valid) :
    range D.R = range (∑ a, D.P a) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine ⟨D.R *ᵥ y, ?_⟩
    change (∑ a, D.P a) *ᵥ (D.R *ᵥ y) = D.R *ᵥ y
    rw [mulVec_mulVec, sum_P_R D hD]
  · rintro x ⟨y, rfl⟩
    refine ⟨((∑ a, (D.d a ^ 2)⁻¹ • residual (D.P a)) +
      W D * D.coreG⁻¹ * (W D)ᵀ) *ᵥ y, ?_⟩
    change D.R *ᵥ (_ *ᵥ y) = (∑ a, D.P a) *ᵥ y
    rw [mulVec_mulVec, R_right_inverse D hD]

/-- For valid data whose local conditions hold, the row length of `D.R` at row `i` is `d` of
the group of `i` (the diagonal formula of `thm:normal`). -/
theorem data_rowLen {p : ℕ} (D : Group.Data p) (hD : D.Valid) (hL : D.LocalOK) (i : Fin p) :
    rowLen D.R i = D.d (D.grp i) := by
  have hii : D.R i i = 1 := (R_diag D hD i).trans (hL _ _ rfl)
  unfold rowLen rowLenSq
  rw [reconstructed_equation D hD]
  simp only [S, mul_diagonal, diagonal_mul, hii, mul_one]
  rw [← pow_two, Real.sqrt_sq (hD.2.1 _).le]


end FixedPoints.Helpers.SameRange
