import FixedPoints.Defs
open Matrix Filter Topology
open FixedPoints.EqualLength
namespace FixedPoints.Proofs.EqualLength.correspondence

open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private lemma trace_proj {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A = A) : A.trace = (A.rank : ℝ) := by
  have hi : IsIdempotentElem A.toLin' := by
    change A.toLin' ∘ₗ A.toLin' = A.toLin'
    rw [← Matrix.toLin'_mul, hA]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  exact (Matrix.trace_toLin'_eq A).symm.trans ht

private lemma rank_scale {p : ℕ} (a : ℝ) (ha : a ≠ 0)
    (A : Matrix (Fin p) (Fin p) ℝ) : (a • A).rank = A.rank := by
  have hle (b : ℝ) (B : Matrix (Fin p) (Fin p) ℝ) : (b • B).rank ≤ B.rank := by
    simpa using Matrix.rank_mul_le_right (b • (1 : Matrix (Fin p) (Fin p) ℝ)) B
  apply Nat.le_antisymm (hle a A)
  simpa [smul_smul, ha] using hle a⁻¹ (a • A)

private lemma outer_ones (p : ℕ) : vecMulVec (ones p) (ones p) = onesMat p := by
  ext i j
  simp [vecMulVec, ones, onesMat]

private lemma dot_ones (p : ℕ) : ones p ⬝ᵥ ones p = (p : ℝ) := by
  simp [dotProduct, ones]

private lemma dot_diag {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) :
    ones p ⬝ᵥ qd Q = Q.trace := by
  simp [dotProduct, ones, qd, Matrix.trace, Matrix.diag]

private lemma J_mul_J (p : ℕ) : onesMat p * onesMat p = (p : ℝ) • onesMat p := by
  rw [← outer_ones, Matrix.vecMulVec_mul_vecMulVec]
  simp [dot_ones, Matrix.vecMulVec_smul, outer_ones]

private lemma H_props {p : ℕ} (hp : 0 < p) :
    H p * H p = H p ∧ (H p)ᵀ = H p ∧ H p *ᵥ ones p = 0 ∧
      H p * onesMat p = 0 ∧ onesMat p * H p = 0 := by
  have hpn : (p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  have hj : (onesMat p)ᵀ = onesMat p := by ext i j; rfl
  have hv : onesMat p *ᵥ ones p = (p : ℝ) • ones p := by
    rw [← outer_ones, Matrix.vecMulVec_mulVec, dot_ones]
    ext i
    simp [ones]
  constructor
  · simp only [H, sub_mul, mul_sub, one_mul, mul_one, smul_mul, Matrix.mul_smul, J_mul_J,
      smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    <;> ring
  constructor
  · simp [H, hj]
  constructor
  · simp [H, Matrix.sub_mulVec, Matrix.smul_mulVec, hv, smul_smul, hpn]
  constructor
  · simp [H, sub_mul, J_mul_J, smul_smul, hpn]
  · simp [H, mul_sub, J_mul_J, smul_smul, hpn]

private lemma H_psd {p : ℕ} (hp : 0 < p) : (H p).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (H p)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, (H_props hp).2.1,
    (H_props hp).1] using h

private lemma proj_center {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (hs : Qᵀ = Q) (ho : Q *ᵥ ones p = 0) :
    Q * onesMat p = 0 ∧ onesMat p * Q = 0 ∧ Q * H p = Q ∧ H p * Q = Q := by
  have hqj : Q * onesMat p = 0 := by
    rw [← outer_ones, Matrix.mul_vecMulVec, ho]
    simp
  have hjq : onesMat p * Q = 0 := by
    have h := congrArg Matrix.transpose hqj
    have hj : (onesMat p)ᵀ = onesMat p := rfl
    simpa only [Matrix.transpose_mul, hs, hj, Matrix.transpose_zero] using h
  exact ⟨hqj, hjq, by simp [H, mul_sub, hqj], by simp [H, sub_mul, hjq]⟩

private lemma proj_complement {p : ℕ} (hp : 0 < p)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hq : IsOrthProj Q) (ho : Q *ᵥ ones p = 0) :
    IsOrthProj (H p - Q) := by
  obtain ⟨hqq, hqt⟩ := hq
  obtain ⟨_, _, hqh, hhq⟩ := proj_center Q hqt ho
  constructor
  · simp only [sub_mul, mul_sub, (H_props hp).1, hqh, hhq, hqq]
    abel
  · simp [Matrix.transpose_sub, (H_props hp).2.1, hqt]



private noncomputable def F {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) :=
  1 - Q + (1 / 2 : ℝ) • (vecMulVec (qd Q) (ones p) + vecMulVec (ones p) (qd Q))

private noncomputable def delta {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  μ Q / 4 - (Q.trace + 2) ^ 2 / (4 * p)

private lemma F_symm {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (hs : Qᵀ = Q) :
    (F Q)ᵀ = F Q := by
  simp [F, hs, add_comm]

private lemma F_diag {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    F Q i i = 1 := by
  simp [F, Matrix.vecMulVec, qd, ones]
  ring

private lemma outer_mul {p : ℕ} (u v w z : Fin p → ℝ) :
    vecMulVec u v * vecMulVec w z = (v ⬝ᵥ w) • vecMulVec u z := by
  simp [Matrix.vecMulVec_mul_vecMulVec]

private lemma outer_right {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (hs : Qᵀ = Q) (u v : Fin p → ℝ) :
    vecMulVec u v * Q = vecMulVec u (Q *ᵥ v) := by
  rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hs]

private lemma F_center {p : ℕ} (hp : 0 < p) (Q : Matrix (Fin p) (Fin p) ℝ)
    (hs : Qᵀ = Q) (ho : Q *ᵥ ones p = 0) :
    H p * F Q * H p = H p - Q := by
  obtain ⟨_, _, hqh, hhq⟩ := proj_center Q hs ho
  have hh := H_props hp
  simp only [F, mul_add, mul_sub, Matrix.mul_smul, add_mul, sub_mul, smul_mul,
    mul_one, one_mul, hhq, hqh, hh.1, Matrix.mul_vecMulVec, hh.2.2.1,
    Matrix.zero_vecMulVec, zero_mul, zero_add, smul_zero, add_zero,
    outer_right _ hh.2.1, Matrix.vecMulVec_zero]

private lemma F_product {p : ℕ} (hp : 0 < p) (Q : Matrix (Fin p) (Fin p) ℝ)
    (hq : IsOrthProj Q) (ho : Q *ᵥ ones p = 0) (hd : Q *ᵥ qd Q = 0) :
    F Q * H p * F Q = F Q + delta Q • onesMat p := by
  have hpn : (p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  have hqj := (proj_center Q hq.2 ho).1
  have hjq := (proj_center Q hq.2 ho).2.1
  have hdo : qd Q ⬝ᵥ ones p = Q.trace := by rw [dotProduct_comm, dot_diag]
  have hc : Q * vecMulVec (qd Q) (ones p) = 0 := by
    simp [Matrix.mul_vecMulVec, hd]
  have hd' : Q * vecMulVec (ones p) (qd Q) = 0 := by
    simp [Matrix.mul_vecMulVec, ho]
  have hc' : vecMulVec (qd Q) (ones p) * Q = 0 := by
    simp [outer_right _ hq.2, ho]
  have hd'' : vecMulVec (ones p) (qd Q) * Q = 0 := by
    simp [outer_right _ hq.2, hd]
  simp only [F, H, mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, smul_mul,
    one_mul, mul_one, hq.1, hc, hd', hc', hd'', hqj, hjq,
    zero_mul, mul_zero, smul_zero, zero_add, add_zero, sub_zero, zero_sub,
    ← outer_ones, outer_mul, dot_ones, dot_diag, hdo, μ,
    smul_add, smul_sub, smul_smul, smul_neg, neg_mul, mul_neg]
  simp only [outer_ones, hqj, hjq, zero_mul, smul_zero, sub_zero, add_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, delta, μ, outer_ones]
  field_simp
  <;> ring

private lemma delta_bound {p : ℕ} (hp : 0 < p) (Q : Matrix (Fin p) (Fin p) ℝ) :
    Q.trace ^ 2 ≤ (p : ℝ) * μ Q := by
  have hpn : (0 : ℝ) < p := by exact_mod_cast hp
  have hn : 0 ≤ (qd Q - (Q.trace / p) • ones p) ⬝ᵥ
      (qd Q - (Q.trace / p) • ones p) := by
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hdo : qd Q ⬝ᵥ ones p = Q.trace := by rw [dotProduct_comm, dot_diag]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    dot_ones, dot_diag, hdo, μ, smul_eq_mul] at hn
  have he : qd Q ⬝ᵥ qd Q - Q.trace / p * Q.trace -
      Q.trace / p * (Q.trace - Q.trace / p * p) =
      μ Q - Q.trace ^ 2 / p := by unfold μ; field_simp; ring
  rw [he] at hn
  simpa [mul_comm] using (div_le_iff₀ hpn).mp (sub_nonneg.mp hn)


private lemma trace_H {p : ℕ} (hp : 0 < p) : (H p).trace = (p : ℝ) - 1 := by
  have hpn : (p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  simp [H, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    ← outer_ones, Matrix.trace_vecMulVec, dot_ones, hpn]

private lemma rank_complement {p : ℕ} (hp : 0 < p)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hq : IsOrthProj Q) (ho : Q *ᵥ ones p = 0) :
    (H p - Q).rank + Q.rank + 1 = p := by
  have ht := trace_proj (H p - Q) (proj_complement hp Q hq ho).1
  rw [Matrix.trace_sub, trace_H hp, trace_proj Q hq.1] at ht
  exact_mod_cast (show ((H p - Q).rank : ℝ) + Q.rank + 1 = p by linarith)

private lemma rank_compression {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (hb : B * H p * B = B) : B.rank = (H p * B * H p).rank := by
  apply Nat.le_antisymm
  · have he : B * (H p * B * H p) * B = B := by
      calc
        _ = (B * H p * B) * H p * B := by simp only [mul_assoc]
        _ = B := by rw [hb, hb]
    calc
      B.rank = (B * (H p * B * H p) * B).rank := congrArg Matrix.rank he.symm
      _ ≤ (H p * B * H p).rank := le_trans (Matrix.rank_mul_le_left _ _)
        (Matrix.rank_mul_le_right _ _)
  · exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

private lemma base_properties {p : ℕ} (hp : 0 < p)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hq : IsOrthProj Q)
    (ho : Q *ᵥ ones p = 0) (hd : Q *ᵥ qd Q = 0) :
    let B := F Q + delta Q • onesMat p
    B.PosSemidef ∧ B * H p * B = B ∧ H p * B * H p = H p - Q ∧
      B.rank = (H p - Q).rank := by
  dsimp only
  have hh := H_props hp
  have hf := F_product hp Q hq ho hd
  have hcenter : H p * (F Q + delta Q • onesMat p) * H p = H p - Q := by
    simp only [mul_add, Matrix.mul_smul, hh.2.2.2.1, smul_zero, add_zero]
    exact F_center hp Q hq.2 ho
  have hprod : (F Q + delta Q • onesMat p) * H p *
      (F Q + delta Q • onesMat p) = F Q + delta Q • onesMat p := by
    simp only [add_mul, smul_mul, hh.2.2.2.2, smul_zero, add_zero, mul_add,
      Matrix.mul_smul, mul_assoc, hh.2.2.2.1, mul_zero, smul_zero, add_zero]
    simpa only [mul_assoc] using hf
  refine ⟨?_, hprod, hcenter, ?_⟩
  · rw [← hf]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, F_symm Q hq.2] using
      (H_psd hp).mul_mul_conjTranspose_same (F Q)
  · rw [rank_compression _ hprod, hcenter]

private lemma parameters {p : ℕ} (hp : 2 ≤ p) (r : ℕ) (hr1 : 1 ≤ r)
    (hr2 : r ≤ p - 1) (Q : Matrix (Fin p) (Fin p) ℝ) (hq : Admissible (p - r) Q) :
    0 < α (p - r) Q ∧ α (p - r) Q * (1 + delta Q) = 1 ∧
      R (p - r) Q = α (p - r) Q • (F Q + delta Q • onesMat p) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hk : 1 ≤ p - r := by omega
  have hkr : ((p - r : ℕ) : ℝ) + r = p := by
    exact_mod_cast (Nat.sub_add_cancel (show r ≤ p by omega))
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have ht : Q.trace = ((p - r : ℕ) : ℝ) - 1 := by
    rw [trace_proj Q hq.1.1, hq.2.1, Nat.cast_sub hk, Nat.cast_one]
  have hb := delta_bound hp0 Q
  have hden : 0 < 4 * (p : ℝ) + p * μ Q - (((p - r : ℕ) : ℝ) + 1) ^ 2 := by
    rw [ht] at hb
    nlinarith
  refine ⟨div_pos (by positivity) hden, ?_, ?_⟩
  · have he : 1 + delta Q =
        (4 * (p : ℝ) + p * μ Q - (((p - r : ℕ) : ℝ) + 1) ^ 2) / (4 * p) := by
      unfold delta
      rw [ht]
      field_simp
      <;> ring
    rw [he]
    unfold α
    rw [div_mul_div_comm, mul_comm (4 * (p : ℝ))]
    exact div_self (mul_ne_zero hden.ne' (by positivity))
  · unfold R F delta
    rw [ht]
    congr 3
    ring

private lemma fixed_of_scalar {p : ℕ} (hp : 0 < p)
    (S : Matrix (Fin p) (Fin p) ℝ) (a : ℝ) (ha : 0 < a)
    (hps : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    (hprod : S * H p * S = a • S) :
    S ∈ FixedPointSet p ∧ EqualRowLengths S := by
  have hlen : ∀ i, rowLen S i = Real.sqrt a := by
    intro i
    simp [rowLen, rowLenSq, hprod, hdiag]
  have hD : D S = Real.sqrt a • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [D, hlen, Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hne : S ≠ onesMat p := by
    intro he
    have hi := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M ⟨0, hp⟩ ⟨0, hp⟩) hprod
    rw [he, (H_props hp).2.2.2.2, zero_mul] at hi
    simp [onesMat] at hi
    linarith
  refine ⟨⟨⟨hps, hdiag, hne⟩, ?_⟩, fun i j => (hlen i).trans (hlen j).symm⟩
  rw [hprod, hD]
  simp only [smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
  rw [← sq, Real.sq_sqrt ha.le]

private lemma forward {p : ℕ} (hp : 2 ≤ p) (r : ℕ) (hr1 : 1 ≤ r)
    (hr2 : r ≤ p - 1) (Q : Matrix (Fin p) (Fin p) ℝ) (hq : Admissible (p - r) Q) :
    R (p - r) Q ∈ FixedPointSet p ∧ (R (p - r) Q).rank = r ∧
      EqualRowLengths (R (p - r) Q) ∧
      R (p - r) Q * H p * R (p - r) Q = α (p - r) Q • R (p - r) Q ∧
      H p * R (p - r) Q * H p = α (p - r) Q • (H p - Q) := by
  have hp0 : 0 < p := by omega
  obtain ⟨ha, had, he⟩ := parameters hp r hr1 hr2 Q hq
  obtain ⟨hps, hprod, hcenter, hrank⟩ := base_properties hp0 Q hq.1 hq.2.2.1 hq.2.2.2
  have hps' : (R (p - r) Q).PosSemidef := by rw [he]; exact hps.smul ha.le
  have hd : ∀ i, R (p - r) Q i i = 1 := by
    intro i
    rw [he]
    simpa [Matrix.add_apply, Matrix.smul_apply, F_diag, onesMat, mul_comm] using had
  have hprod' : R (p - r) Q * H p * R (p - r) Q = α (p - r) Q • R (p - r) Q := by
    rw [he]
    simp only [smul_mul, Matrix.mul_smul, hprod]
  have hr : (R (p - r) Q).rank = r := by
    rw [he, rank_scale _ ha.ne' _, hrank]
    have h := rank_complement hp0 Q hq.1 hq.2.2.1
    rw [hq.2.1] at h
    omega
  obtain ⟨hf, hl⟩ := fixed_of_scalar hp0 _ _ ha hps' hd hprod'
  refine ⟨hf, hr, hl, hprod', ?_⟩
  rw [he]
  simp only [Matrix.mul_smul, smul_mul, hcenter]


private lemma gram_zero {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (h : A * Aᵀ = 0) : A = 0 := by
  ext i j
  have hi : A i ⬝ᵥ A i = 0 := by
    simpa [Matrix.mul_apply, dotProduct] using congrArg (fun M => M i i) h
  have hv : A i = 0 := dotProduct_self_eq_zero.mp hi
  exact congrFun hv j

private lemma uncentered_constant {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hd : ∀ i, S i i = 1) (hz : S * H p = 0) : S = onesMat p := by
  have he : S = (p : ℝ)⁻¹ • vecMulVec (S *ᵥ ones p) (ones p) := by
    simpa only [H, mul_sub, mul_one, Matrix.mul_smul, ← outer_ones,
      Matrix.mul_vecMulVec, sub_eq_zero] using hz
  ext i j
  have hi := congrArg (fun M => M i i) he
  have hij := congrArg (fun M => M i j) he
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, ones, mul_one,
    hd] at hi hij
  simpa [onesMat] using hij.trans hi.symm

private lemma scalar_of_fixed {p : ℕ} (hp : 0 < p)
    (S : Matrix (Fin p) (Fin p) ℝ) (hf : S ∈ FixedPointSet p)
    (hl : EqualRowLengths S) : ∃ a : ℝ, 0 < a ∧ Sᵀ = S ∧ S * H p * S = a • S := by
  have hs : Sᵀ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hf.1.1.isHermitian.eq
  let d := rowLen S ⟨0, hp⟩
  have hlen : ∀ i, rowLen S i = d := fun i => hl i ⟨0, hp⟩
  have hD : D S = d • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [D, hlen, Matrix.diagonal_apply, Matrix.one_apply, hij]
  have he : S * H p * S = d ^ 2 • S := by
    rw [hf.2, hD]
    simp [smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  have hn : d ^ 2 ≠ 0 := by
    intro hd
    have hz : S * H p * S = 0 := by simpa [hd] using he
    have hg : (S * H p) * (S * H p)ᵀ = 0 := by
      rw [Matrix.transpose_mul, hs, (H_props hp).2.1]
      calc
        S * H p * (H p * S) = S * (H p * H p) * S := by simp only [mul_assoc]
        _ = 0 := by rw [(H_props hp).1, hz]
    exact hf.1.2.2 (uncentered_constant S hf.1.2.1 (gram_zero _ hg))
  exact ⟨d ^ 2, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn), hs, he⟩

private lemma center_expansion {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hs : Sᵀ = S) :
    H p * S * H p = S - (p : ℝ)⁻¹ •
      (vecMulVec (S *ᵥ ones p) (ones p) + vecMulVec (ones p) (S *ᵥ ones p)) +
      ((p : ℝ)⁻¹ ^ 2 * (ones p ⬝ᵥ S *ᵥ ones p)) • onesMat p := by
  have hsj : S * onesMat p = vecMulVec (S *ᵥ ones p) (ones p) := by
    rw [← outer_ones, Matrix.mul_vecMulVec]
  have hjs : onesMat p * S = vecMulVec (ones p) (S *ᵥ ones p) := by
    rw [← outer_ones, outer_right _ hs]
  have hjsj : onesMat p * S * onesMat p = (ones p ⬝ᵥ S *ᵥ ones p) • onesMat p := by
    rw [hjs, ← outer_ones, outer_mul, dotProduct_comm]
  calc
    _ = S - (p : ℝ)⁻¹ • (onesMat p * S) - (p : ℝ)⁻¹ • (S * onesMat p) +
        ((p : ℝ)⁻¹ ^ 2) • (onesMat p * S * onesMat p) := by
      simp only [H, sub_mul, mul_sub, one_mul, mul_one, smul_mul, Matrix.mul_smul]
      module
    _ = _ := by rw [hjsj, hsj, hjs]; module

private lemma reconstruct_center {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hs : Sᵀ = S) (hd : ∀ i, S i i = 1) (a : ℝ) (ha : a ≠ 0) :
    S = a • F (H p - a⁻¹ • (H p * S * H p)) + (1 - a) • onesMat p := by
  rw [center_expansion S hs]
  ext i j
  simp [F, qd, H, Matrix.vecMulVec_apply, ones, onesMat, hd]
  field_simp
  <;> ring

private lemma inverse_projection {p : ℕ} (hp : 0 < p)
    (S : Matrix (Fin p) (Fin p) ℝ) (hs : Sᵀ = S)
    (a : ℝ) (ha : a ≠ 0) (he : S * H p * S = a • S) :
    let Q := H p - a⁻¹ • (H p * S * H p)
    IsOrthProj Q ∧ Q *ᵥ ones p = 0 ∧ Q * S = 0 ∧ Q.rank + S.rank + 1 = p := by
  let B := a⁻¹ • S
  let T := H p * B * H p
  have hb : B * H p * B = B := by
    dsimp [B]
    simp only [smul_mul, Matrix.mul_smul, he, smul_smul]
    congr 1
    field_simp
  have hbt : Bᵀ = B := by simp [B, hs]
  have htt : Tᵀ = T := by simp [T, Matrix.transpose_mul, hbt, (H_props hp).2.1, mul_assoc]
  have hto : T *ᵥ ones p = 0 := by
    simp [T, ← Matrix.mulVec_mulVec, (H_props hp).2.2.1]
  have htt' : T * T = T := by
    calc
      _ = H p * B * (H p * H p) * B * H p := by dsimp [T]; simp only [mul_assoc]
      _ = H p * (B * H p * B) * H p := by rw [(H_props hp).1]; simp only [mul_assoc]
      _ = T := by rw [hb]
  have hQ : H p - a⁻¹ • (H p * S * H p) = H p - T := by
    simp [T, B, Matrix.mul_smul, smul_mul]
  rw [hQ]
  have hproj := proj_complement hp T ⟨htt', htt⟩ hto
  refine ⟨hproj, ?_, ?_, ?_⟩
  · simp [Matrix.sub_mulVec, (H_props hp).2.2.1, hto]
  · have htS : T * S = H p * S := by
      dsimp [T, B]
      calc
        _ = a⁻¹ • (H p * (S * H p * S)) := by simp [Matrix.mul_smul, smul_mul, mul_assoc]
        _ = H p * S := by simp [he, Matrix.mul_smul, smul_smul, ha]
    simp [sub_mul, htS]
  · have hrc := rank_complement hp T ⟨htt', htt⟩ hto
    have hrt : T.rank = S.rank := by
      rw [← rank_scale a⁻¹ (inv_ne_zero ha) S]
      exact (rank_compression B hb).symm
    rw [hrt] at hrc
    omega


private lemma moment_from_form {p : ℕ} (hp : 0 < p)
    (S Q : Matrix (Fin p) (Fin p) ℝ) (hq : IsOrthProj Q)
    (ho : Q *ᵥ ones p = 0) (hz : Q * S = 0) (a : ℝ) (ha : a ≠ 0)
    (he : S = a • F Q + (1 - a) • onesMat p) : Q *ᵥ qd Q = 0 := by
  have hqj := (proj_center Q hq.2 ho).1
  have hqf : Q * F Q = (1 / 2 : ℝ) • vecMulVec (Q *ᵥ qd Q) (ones p) := by
    simp [F, mul_add, mul_sub, Matrix.mul_smul, hq.1, Matrix.mul_vecMulVec, ho]
  funext i
  have hi := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => (Q * M) i ⟨0, hp⟩) he
  simpa [hz, mul_add, Matrix.mul_smul, hqf, hqj, Matrix.vecMulVec_apply, ones,
    mul_eq_zero, ha] using hi.symm

private lemma identify {p : ℕ} (hp : 2 ≤ p) (r : ℕ) (hr1 : 1 ≤ r)
    (hr2 : r ≤ p - 1) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (hq : Admissible (p - r) Q) (hdiag : ∀ i, S i i = 1)
    (a : ℝ) (ha : 0 < a) (he : S * H p * S = a • S)
    (hform : S = a • F Q + (1 - a) • onesMat p) : S = R (p - r) Q := by
  have hp0 : 0 < p := by omega
  have hh := H_props hp0
  have hpcalc : S * H p * S = a • (a • (F Q + delta Q • onesMat p)) := by
    calc
      _ = a • (a • (F Q * H p * F Q)) := by
        rw [hform]
        simp only [add_mul, smul_mul, hh.2.2.2.2, smul_zero, add_zero, mul_add,
          Matrix.mul_smul, mul_assoc, hh.2.2.2.1, mul_zero, smul_zero, add_zero]
      _ = _ := by rw [F_product hp0 Q hq.1 hq.2.2.1 hq.2.2.2]
  have hS : S = a • (F Q + delta Q • onesMat p) := by
    have h := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => a⁻¹ • M) (he.symm.trans hpcalc)
    simpa [smul_smul, ha.ne', mul_assoc] using h
  have had : a * (1 + delta Q) = 1 := by
    have h := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M ⟨0, hp0⟩ ⟨0, hp0⟩) hS
    simpa [hdiag, F_diag, onesMat] using h.symm
  obtain ⟨_, hα, hR⟩ := parameters hp r hr1 hr2 Q hq
  have hn : 1 + delta Q ≠ 0 := by intro hz; rw [hz, mul_zero] at had; norm_num at had
  have haα : a = α (p - r) Q := mul_right_cancel₀ hn (had.trans hα.symm)
  rw [hS, haα, hR]

private lemma inverse_unique {p : ℕ} (hp : 2 ≤ p) (r : ℕ) (hr1 : 1 ≤ r)
    (hr2 : r ≤ p - 1) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (hq : Admissible (p - r) Q) (hdiag : ∀ i, S i i = 1)
    (a : ℝ) (ha : 0 < a) (he : S * H p * S = a • S)
    (hS : S = R (p - r) Q) : Q = H p - a⁻¹ • (H p * S * H p) := by
  have hp0 : 0 < p := by omega
  have hf := forward hp r hr1 hr2 Q hq
  have hprod : S * H p * S = α (p - r) Q • S := by
    simpa only [← hS] using hf.2.2.2.1
  have hcenter : H p * S * H p = α (p - r) Q • (H p - Q) := by
    simpa only [← hS] using hf.2.2.2.2
  have haα : a = α (p - r) Q := by
    have h := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M ⟨0, hp0⟩ ⟨0, hp0⟩)
      (he.symm.trans hprod)
    simpa [hdiag] using h
  rw [hcenter, ← haα, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  abel

theorem solution :
    ∀ {p : ℕ} (hp : 2 ≤ p) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1), (∀ Q, Admissible (p - r) Q → R (p - r) Q ∈ FixedPointSet p ∧ (R (p - r) Q).rank = r ∧ EqualRowLengths (R (p - r) Q)) ∧ ∀ S : Matrix (Fin p) (Fin p) ℝ, S ∈ FixedPointSet p → S.rank = r → EqualRowLengths S → ∃! Q, Admissible (p - r) Q ∧ S = R (p - r) Q := by
  intro p hp r hr1 hr2
  constructor
  · intro Q hq
    have hf := forward hp r hr1 hr2 Q hq
    exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  · intro S hf hr hl
    have hp0 : 0 < p := by omega
    obtain ⟨a, ha, hs, he⟩ := scalar_of_fixed hp0 S hf hl
    let Q := H p - a⁻¹ • (H p * S * H p)
    obtain ⟨hq, ho, hz, hqr⟩ := inverse_projection hp0 S hs a ha.ne' he
    have hform : S = a • F Q + (1 - a) • onesMat p :=
      reconstruct_center S hs hf.1.2.1 a ha.ne'
    have hm : Q *ᵥ qd Q = 0 := moment_from_form hp0 S Q hq ho hz a ha.ne' hform
    have hqa : Admissible (p - r) Q := by
      refine ⟨hq, ?_, ho, hm⟩
      change Q.rank + S.rank + 1 = p at hqr
      rw [hr] at hqr
      omega
    refine ⟨Q, ⟨hqa, identify hp r hr1 hr2 S Q hqa hf.1.2.1 a ha he hform⟩, ?_⟩
    intro Q' hQ'
    exact inverse_unique hp r hr1 hr2 S Q' hQ'.1 hf.1.2.1 a ha he hQ'.2

end FixedPoints.Proofs.EqualLength.correspondence
