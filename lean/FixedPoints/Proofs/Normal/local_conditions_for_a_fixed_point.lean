import FixedPoints.Defs
import FixedPoints.Group
open FixedPoints.Normal
namespace FixedPoints.Proofs.Normal.local_conditions_for_a_fixed_point

open Matrix FixedPoints
open scoped BigOperators

lemma proj_dir {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) :
    P *ᵥ Group.dir P = Group.dir P := by
  simp only [Group.dir, mulVec_smul, mulVec_mulVec, hP.1]

lemma proj_mean {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) :
    (P *ᵥ ones p) ⬝ᵥ ones p = Group.mean P := by
  unfold Group.mean
  rw [dotProduct_mulVec, ← vecMul_transpose P, hP.2, vecMul_vecMul, hP.1]

lemma dir_norm {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (ht : 0 < Group.mean P) :
    Group.dir P ⬝ᵥ Group.dir P = 1 := by
  rw [Group.dir, smul_dotProduct, dotProduct_smul]
  change (Real.sqrt (Group.mean P))⁻¹ * ((Real.sqrt (Group.mean P))⁻¹ * Group.mean P) = 1
  have hn := ne_of_gt (Real.sqrt_pos.2 ht)
  field_simp
  nlinarith [Real.sq_sqrt ht.le]

lemma dir_mean {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) :
    Group.dir P ⬝ᵥ ones p = Real.sqrt (Group.mean P) := by
  rw [Group.dir, smul_dotProduct, proj_mean P hP]
  change (Real.sqrt (Group.mean P))⁻¹ * Group.mean P = _
  by_cases h : Real.sqrt (Group.mean P) = 0
  · simp [h]
  · field_simp
    exact (Real.sq_sqrt (Group.mean_nonneg P)).symm

noncomputable def Q {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) :=
  P - vecMulVec (Group.dir P) (Group.dir P)

lemma Q_symm {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) :
    (Q P)ᵀ = Q P := by simp [Q, transpose_sub, transpose_vecMulVec, hP.2]

lemma Q_dir {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) :
    Q P *ᵥ Group.dir P = 0 := by
  by_cases ht : 0 < Group.mean P
  · simp [Q, sub_mulVec, vecMulVec_mulVec, proj_dir P hP, dir_norm P ht]
  · have hz : Group.mean P = 0 := le_antisymm (le_of_not_gt ht) (Group.mean_nonneg P)
    simp [Group.dir_of_mean_eq_zero hz]

lemma Q_proj {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) :
    Q P * Q P = Q P := by
  have hpw : P * vecMulVec (Group.dir P) (Group.dir P) =
      vecMulVec (Group.dir P) (Group.dir P) := by rw [mul_vecMulVec, proj_dir P hP]
  have hwp : vecMulVec (Group.dir P) (Group.dir P) * P =
      vecMulVec (Group.dir P) (Group.dir P) := by
    simpa [transpose_mul, transpose_vecMulVec, hP.2] using congrArg Matrix.transpose hpw
  have hqw : Q P * vecMulVec (Group.dir P) (Group.dir P) = 0 := by
    rw [mul_vecMulVec, Q_dir P hP, zero_vecMulVec]
  rw [Q, mul_sub, ← Q, hqw, sub_zero, Q, sub_mul, hP.1, hwp]

lemma Q_psd {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) :
    (Q P).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (Q P)
  simpa only [conjTranspose_eq_transpose_of_trivial, Q_symm P hP, Q_proj P hP] using h

lemma Q_ones {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) :
    Q P *ᵥ ones p = 0 := by
  rw [Q, sub_mulVec, vecMulVec_mulVec, dir_mean P hP]
  by_cases ht : 0 < Group.mean P
  · simp [Group.dir, smul_smul, ne_of_gt (Real.sqrt_pos.2 ht)]
  · have hz : Group.mean P = 0 := le_antisymm (le_of_not_gt ht) (Group.mean_nonneg P)
    have hv : P *ᵥ ones p = 0 := by
      have := hz
      unfold Group.mean at this
      exact (dotProduct_self_eq_zero).1 this
    simp [hv, hz]

variable {p : ℕ} (data : Group.Data p) (hv : data.Valid)

lemma core_mem (k : Fin data.J.card) : data.coreEmb k ∈ data.J := by
  exact data.J.orderEmbOfFin_mem rfl k

lemma core_props : data.coreG.PosSemidef ∧
    data.coreG * Core.K0 p data.coreT * data.coreG =
      Core.E data.coreAlpha * data.coreG * Core.E data.coreAlpha := by
  unfold Group.Data.coreG Core.G
  split_ifs with hex
  · exact ⟨(Classical.choose_spec hex.exists).1.posSemidef,
      (Classical.choose_spec hex.exists).2⟩
  · exact ⟨Matrix.PosSemidef.zero, by simp⟩

lemma dir_supp {s : ℕ} (grp : Fin p → Fin s) (a : Fin s)
    (P : Matrix (Fin p) (Fin p) ℝ) (hs : Group.SupportedOn grp a P)
    (i : Fin p) (hi : grp i ≠ a) : Group.dir P i = 0 := by
  have hz : ∀ j, P i j = 0 := fun j => by
    by_contra h; exact hi (hs i j h).1
  simp [Group.dir, mulVec, dotProduct, hz]

lemma Q_supp {s : ℕ} (grp : Fin p → Fin s) (a : Fin s)
    (P : Matrix (Fin p) (Fin p) ℝ) (hs : Group.SupportedOn grp a P) :
    Group.SupportedOn grp a (Q P) := by
  intro i j hij
  constructor
  · by_contra hi
    have hp : P i j = 0 := by by_contra hh; exact hi (hs i j hh).1
    exact hij (by simp [Q, hp, vecMulVec_apply, dir_supp grp a P hs i hi])
  · by_contra hj
    have hp : P i j = 0 := by by_contra hh; exact hj (hs i j hh).2
    exact hij (by simp [Q, hp, vecMulVec_apply, dir_supp grp a P hs j hj])

lemma supp_mul_zero {s : ℕ} (grp : Fin p → Fin s) {a b : Fin s}
    (P T : Matrix (Fin p) (Fin p) ℝ) (hp : Group.SupportedOn grp a P)
    (ht : Group.SupportedOn grp b T) (hab : a ≠ b) : P * T = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : P i k = 0
  · simp [h]
  · have hz : T k j = 0 := by
      by_contra hn
      exact hab ((hp i k h).2.symm.trans (ht k j hn).1)
    simp [hz]

include hv in
lemma Q_mul (a b : Fin data.s) :
    Q (data.P a) * Q (data.P b) = if a = b then Q (data.P a) else 0 := by
  split_ifs with h
  · subst b; exact Q_proj _ (hv.1 a).1
  · exact supp_mul_zero data.grp _ _
      (Q_supp _ _ _ (hv.1 a).2.1) (Q_supp _ _ _ (hv.1 b).2.1) h

include hv in
lemma Q_dir_all (a b : Fin data.s) : Q (data.P a) *ᵥ Group.dir (data.P b) = 0 := by
  by_cases h : a = b
  · subst b; exact Q_dir _ (hv.1 a).1
  · ext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hz : Q (data.P a) i j = 0
    · simp [hz]
    · have hj := (Q_supp _ _ _ (hv.1 a).2.1) i j hz
      rw [dir_supp data.grp b _ (hv.1 b).2.1 j (by rw [hj.2]; exact h), mul_zero]

noncomputable def A := ∑ a, (data.d a ^ 2) • Q (data.P a)
noncomputable def U : Matrix (Fin p) (Fin data.J.card) ℝ :=
  fun i k => Group.dir (data.P (data.coreEmb k)) i
noncomputable def E : Matrix (Fin p) (Fin p) ℝ := diagonal (fun i => data.d (data.grp i))

include hv in
lemma A_psd : (A data).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro a _
  exact (Q_psd _ (hv.1 a).1).smul (sq_nonneg _)

include hv in
lemma A_symm : (A data)ᵀ = A data := by
  exact (A_psd data hv).isHermitian.eq

include hv in
lemma A_ones : A data *ᵥ ones p = 0 := by
  simp [A, sum_mulVec, smul_mulVec, Q_ones _ (hv.1 _).1]

include hv in
lemma A_U : A data * U data = 0 := by
  ext i k
  change (A data *ᵥ Group.dir (data.P (data.coreEmb k))) i = 0
  simp [A, sum_mulVec, smul_mulVec, Q_dir_all data hv]

include hv in
lemma E_Q (a : Fin data.s) : E data * Q (data.P a) = data.d a • Q (data.P a) := by
  ext i j
  simp only [E, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hz : Q (data.P a) i j = 0
  · simp [hz]
  · rw [(Q_supp _ _ _ (hv.1 a).2.1 i j hz).1]

include hv in
lemma Q_E (a : Fin data.s) : Q (data.P a) * E data = data.d a • Q (data.P a) := by
  have := congrArg Matrix.transpose (E_Q data hv a)
  simpa [transpose_mul, E, Q_symm _ (hv.1 a).1] using this

include hv in
lemma A_square : A data * A data = E data * A data * E data := by
  simp only [A, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Q_mul data hv]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [E_Q data hv, Matrix.smul_mul, Q_E data hv, smul_smul]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  ring

include hv in
lemma U_E : E data * U data = U data * Core.E data.coreAlpha := by
  ext i k
  simp only [E, diagonal_mul, Core.E, mul_diagonal, U]
  have hs : Real.sqrt (data.coreAlpha k) = data.d (data.coreEmb k) :=
    Real.sqrt_sq (hv.2.1 _).le
  rw [hs]
  by_cases hi : data.grp i = data.coreEmb k
  · rw [hi, mul_comm]
  · rw [dir_supp data.grp _ _ (hv.1 _).2.1 i hi, mul_zero, zero_mul]


include hv in
lemma dirs_orth (a b : Fin data.s) (hab : a ≠ b) :
    Group.dir (data.P a) ⬝ᵥ Group.dir (data.P b) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : data.grp i = a
  · rw [dir_supp data.grp b _ (hv.1 b).2.1 i (by rw [hi]; exact hab), mul_zero]
  · rw [dir_supp data.grp a _ (hv.1 a).2.1 i hi, zero_mul]

include hv in
lemma U_gram : (U data)ᵀ * U data = 1 := by
  ext k l
  change Group.dir (data.P (data.coreEmb k)) ⬝ᵥ Group.dir (data.P (data.coreEmb l)) = _
  by_cases h : k = l
  · subst l
    have ht : 0 < Group.mean (data.P (data.coreEmb k)) := by
      have := core_mem data k
      simpa [Group.Data.J] using this
    simp [dir_norm _ ht]
  · rw [dirs_orth data hv _ _ (fun hh => h (data.coreEmb.injective hh))]
    simp [h]

include hv in
lemma U_ones : (U data)ᵀ *ᵥ ones p = Core.q data.coreT := by
  ext k
  exact dir_mean _ (hv.1 _).1

lemma ones_outer (n : ℕ) : onesMat n = vecMulVec (ones n) (ones n) := by
  ext i j; simp [onesMat, ones, vecMulVec_apply]

include hv in
lemma U_H : (U data)ᵀ * H p * U data = Core.K0 p data.coreT := by
  rw [H, ones_outer, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, U_ones data hv, U_gram data hv]
  simp [Core.K0, Core.K]

include hv in
lemma A_H : A data * H p = A data := by
  rw [H, ones_outer, mul_sub, mul_one, Matrix.mul_smul, mul_vecMulVec, A_ones data hv]
  simp

include hv in
lemma H_A : H p * A data = A data := by
  have := congrArg Matrix.transpose (A_H data hv)
  simpa [transpose_mul, A_symm data hv, H, ones_outer, transpose_vecMulVec] using this

lemma sum_core {V : Type*} [AddCommMonoid V] (f : Fin data.s → V)
    (hz : ∀ a, a ∉ data.J → f a = 0) : ∑ a, f a = ∑ k, f (data.coreEmb k) := by
  symm
  apply Fintype.sum_of_injective data.coreEmb data.coreEmb.injective
  · intro a ha
    apply hz a
    intro hj
    apply ha
    simpa [Group.Data.coreEmb] using hj
  · intro k; rfl

lemma Gfull_core (k l : Fin data.J.card) :
    data.Gfull (data.coreEmb k) (data.coreEmb l) = data.coreG k l := by
  rw [Group.Data.Gfull, dif_pos ⟨core_mem data k, core_mem data l⟩]
  change data.coreG ((data.J.orderIsoOfFin rfl).symm (data.J.orderIsoOfFin rfl k))
    ((data.J.orderIsoOfFin rfl).symm (data.J.orderIsoOfFin rfl l)) = _
  simp only [OrderIso.symm_apply_apply]

lemma R_decomp : data.R = A data + U data * data.coreG * (U data)ᵀ := by
  unfold Group.Data.R
  change A data + _ = _
  congr 1
  rw [sum_core data _ (by
    intro a ha
    simp [data.Gfull_of_not_mem_left _ ha])]
  trans ∑ k, ∑ l, data.Gfull (data.coreEmb k) (data.coreEmb l) •
    vecMulVec (Group.dir (data.P (data.coreEmb k))) (Group.dir (data.P (data.coreEmb l)))
  · apply Finset.sum_congr rfl
    intro k _
    apply sum_core data
    intro b hb
    simp [data.Gfull_of_not_mem_right _ hb]
  · simp_rw [Gfull_core]
    ext i j
    simp only [U, Matrix.mul_apply, transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

include hv in
lemma R_psd : data.R.PosSemidef := by
  rw [R_decomp]
  apply (A_psd data hv).add
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (core_props data).1.mul_mul_conjTranspose_same (U data)


include hv in
lemma R_equation : data.R * H p * data.R = E data * data.R * E data := by
  let C := U data * data.coreG * (U data)ᵀ
  have hta : (U data)ᵀ * A data = 0 := by
    simpa [transpose_mul, A_symm data hv] using congrArg Matrix.transpose (A_U data hv)
  have hte : (U data)ᵀ * E data = Core.E data.coreAlpha * (U data)ᵀ := by
    simpa [transpose_mul, E, Core.E] using congrArg Matrix.transpose (U_E data hv)
  have hac : A data * C = 0 := by
    dsimp [C]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, A_U data hv]
    simp
  have hca : C * A data = 0 := by
    dsimp [C]
    rw [Matrix.mul_assoc, hta]
    simp
  have hcc : C * H p * C = E data * C * E data := by
    calc
      C * H p * C = U data *
          (data.coreG * ((U data)ᵀ * H p * U data) * data.coreG) * (U data)ᵀ := by
            simp only [C, Matrix.mul_assoc]
      _ = U data * (Core.E data.coreAlpha * data.coreG * Core.E data.coreAlpha) *
          (U data)ᵀ := by rw [U_H data hv, (core_props data).2]
      _ = (U data * Core.E data.coreAlpha) * data.coreG *
          (Core.E data.coreAlpha * (U data)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (E data * U data) * data.coreG * ((U data)ᵀ * E data) := by
          rw [← U_E data hv, ← hte]
      _ = E data * C * E data := by simp only [C, Matrix.mul_assoc]
  rw [R_decomp]
  change (A data + C) * H p * (A data + C) = E data * (A data + C) * E data
  simp only [add_mul, mul_add]
  rw [A_H data hv, hac, Matrix.mul_assoc C (H p) (A data),
    H_A data hv, hca, hcc, A_square data hv]
  simp

lemma sum_group {V : Type*} [AddCommMonoid V] (i : Fin p) (f : Fin data.s → V)
    (hz : ∀ a, a ≠ data.grp i → f a = 0) : ∑ a, f a = f (data.grp i) := by
  exact Finset.sum_eq_single _ (fun a _ ha => hz a ha) (by simp)

include hv in
lemma R_diag (i : Fin p) : data.R i i =
    data.d (data.grp i) ^ 2 *
      (data.P (data.grp i) i i - Group.dir (data.P (data.grp i)) i ^ 2) +
    data.Gfull (data.grp i) (data.grp i) * Group.dir (data.P (data.grp i)) i ^ 2 := by
  have hw : ∀ a, a ≠ data.grp i → Group.dir (data.P a) i = 0 :=
    fun a ha => dir_supp data.grp a _ (hv.1 a).2.1 i (Ne.symm ha)
  have hp : ∀ a, a ≠ data.grp i → data.P a i i = 0 := by
    intro a ha
    by_contra hn
    exact ha ((hv.1 a).2.1 i i hn).1.symm
  simp only [Group.Data.R, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, vecMulVec_apply]
  rw [sum_group data i _ (by intro a ha; simp [hw a ha, hp a ha])]
  rw [sum_group data i _ (by intro a ha; simp [hw a ha])]
  rw [sum_group data i _ (by intro a ha; simp [hw a ha])]
  ring

include hv in
lemma diag_iff : (∀ i, data.R i i = 1) ↔ data.LocalOK := by
  constructor
  · intro h a i hi
    have hh := h i
    rw [R_diag data hv i, hi] at hh
    exact hh
  · intro h i
    rw [R_diag data hv]
    exact h _ _ rfl

include hv in
lemma p_pos : 0 < p := by
  have hnon : (0 : ℝ) ≤ ∑ a, Group.mean (data.P a) :=
    Finset.sum_nonneg fun a _ => Group.mean_nonneg _
  exact_mod_cast lt_of_le_of_lt hnon hv.2.2

lemma H_ones (hp : 0 < p) : H p * onesMat p = 0 := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [H, sub_mul, one_mul, Matrix.smul_mul]
  ext i j
  simp [onesMat, Matrix.mul_apply, hp']

include hv in
lemma fixed_iff_diag : data.R ∈ FixedPointSet p ↔ ∀ i, data.R i i = 1 := by
  constructor
  · intro h
    exact h.1.2.1
  · intro hd
    have hlen : ∀ i, rowLen data.R i = data.d (data.grp i) := by
      intro i
      unfold rowLen rowLenSq
      rw [R_equation data hv]
      simp only [E, mul_diagonal, diagonal_mul, hd i, mul_one]
      rw [← pow_two, Real.sqrt_sq (hv.2.1 _).le]
    have hD : D data.R = E data := by
      unfold D E
      congr 1
      exact funext hlen
    have hne : data.R ≠ onesMat p := by
      intro heq
      have he := R_equation data hv
      rw [heq, Matrix.mul_assoc, H_ones (p_pos data hv), mul_zero] at he
      let i : Fin p := ⟨0, p_pos data hv⟩
      have hi := congrArg (fun M => M i i) he
      simp only [E, mul_diagonal, diagonal_mul, Matrix.zero_apply, onesMat,
        Matrix.of_apply, mul_one] at hi
      have hh := sq_pos_of_pos (hv.2.1 (data.grp i))
      nlinarith
    exact ⟨⟨R_psd data hv, hd, hne⟩, by rw [hD]; exact R_equation data hv⟩

theorem solution :
    ∀ {p : ℕ} (data : Group.Data p) (hValid : data.Valid),
  data.R ∈ FixedPointSet p ↔
    ∀ a : Fin data.s,
      (a ∉ data.J → ∀ i : Fin (data.size a),
        data.d a ^ 2 * data.localP a i i = 1) ∧
      (a ∈ data.J → ∀ i : Fin (data.size a),
        data.d a ^ 2 *
            (data.localP a i i - Group.dir (data.localP a) i ^ 2) +
          data.Gfull a a * Group.dir (data.localP a) i ^ 2 = 1) := by
  intro p data hv
  exact (fixed_iff_diag data hv).trans ((diag_iff data hv).trans
    (data.localOK_iff_local (fun a => (hv.1 a).2.1)))

end FixedPoints.Proofs.Normal.local_conditions_for_a_fixed_point
